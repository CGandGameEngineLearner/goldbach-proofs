import Mathlib

namespace MazurTorsion.Kubert

private lemma vc_negY (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ) (x y : ℚ) :
    W.toAffine.negY ((C.u : ℚ) ^ 2 * x + C.r)
        ((C.u : ℚ) ^ 3 * y + (C.u : ℚ) ^ 2 * C.s * x + C.t)
      = (C.u : ℚ) ^ 3 * (C • W).toAffine.negY x y + (C.u : ℚ) ^ 2 * C.s * x + C.t := by
  simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.variableChange_a₁,
    WeierstrassCurve.variableChange_a₃]
  field

private lemma vc_negY_ne (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ)
    {x₁ x₂ y₁ y₂ : ℚ} (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    ¬((C.u : ℚ) ^ 2 * x₁ + C.r = (C.u : ℚ) ^ 2 * x₂ + C.r ∧
      (C.u : ℚ) ^ 3 * y₁ + (C.u : ℚ) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
        ((C.u : ℚ) ^ 2 * x₂ + C.r) ((C.u : ℚ) ^ 3 * y₂ + (C.u : ℚ) ^ 2 * C.s * x₂ + C.t)) := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  intro ⟨hX, hY⟩
  have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
  subst hx
  rw [vc_negY] at hY
  exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY)⟩

private lemma vc_addX (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ)
    (x₁ x₂ ℓ : ℚ) :
    W.toAffine.addX ((C.u : ℚ) ^ 2 * x₁ + C.r) ((C.u : ℚ) ^ 2 * x₂ + C.r) ((C.u : ℚ) * ℓ + C.s)
      = (C.u : ℚ) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.variableChange_a₁,
    WeierstrassCurve.variableChange_a₂]
  field

private lemma vc_negAddY (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ)
    (x₁ x₂ y₁ ℓ : ℚ) :
    W.toAffine.negAddY ((C.u : ℚ) ^ 2 * x₁ + C.r) ((C.u : ℚ) ^ 2 * x₂ + C.r)
        ((C.u : ℚ) ^ 3 * y₁ + (C.u : ℚ) ^ 2 * C.s * x₁ + C.t) ((C.u : ℚ) * ℓ + C.s)
      = (C.u : ℚ) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
        + (C.u : ℚ) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp [WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂]
  field

private lemma vc_addY (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ)
    (x₁ x₂ y₁ ℓ : ℚ) :
    W.toAffine.addY ((C.u : ℚ) ^ 2 * x₁ + C.r) ((C.u : ℚ) ^ 2 * x₂ + C.r)
        ((C.u : ℚ) ^ 3 * y₁ + (C.u : ℚ) ^ 2 * C.s * x₁ + C.t) ((C.u : ℚ) * ℓ + C.s)
      = (C.u : ℚ) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
        + (C.u : ℚ) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [WeierstrassCurve.Affine.addY, vc_negAddY, vc_addX, vc_negY]

private lemma vc_slope (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ)
    {x₁ x₂ y₁ y₂ : ℚ}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : ℚ) ^ 2 * x₁ + C.r) ((C.u : ℚ) ^ 2 * x₂ + C.r)
        ((C.u : ℚ) ^ 3 * y₁ + (C.u : ℚ) ^ 2 * C.s * x₁ + C.t)
        ((C.u : ℚ) ^ 3 * y₂ + (C.u : ℚ) ^ 2 * C.s * x₂ + C.t)
      = (C.u : ℚ) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hΦy : (C.u : ℚ) ^ 3 * y₁ + (C.u : ℚ) ^ 2 * C.s * x₁ + C.t
        ≠ W.toAffine.negY ((C.u : ℚ) ^ 2 * x₁ + C.r)
            ((C.u : ℚ) ^ 3 * y₁ + (C.u : ℚ) ^ 2 * C.s * x₁ + C.t) := by
      rw [vc_negY]
      exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
    rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
      ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
      div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
    simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
      WeierstrassCurve.variableChange_a₄]
    field
  · have hΦx : (C.u : ℚ) ^ 2 * x₁ + C.r ≠ (C.u : ℚ) ^ 2 * x₂ + C.r := by
      simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
    rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
    have h1 := sub_ne_zero.mpr hΦx
    have h2 := sub_ne_zero.mpr hx
    field

private lemma vc_equation (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ)
    (x y : ℚ) :
    W.toAffine.Equation ((C.u : ℚ) ^ 2 * x + C.r)
        ((C.u : ℚ) ^ 3 * y + (C.u : ℚ) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.equation_iff', WeierstrassCurve.variableChange_a₁,
    WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
    WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₆,
    Units.val_inv_eq_inv_val, field]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h

private lemma vc_polynomialY (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ)
    (x y : ℚ) :
    W.toAffine.polynomialY.evalEval ((C.u : ℚ) ^ 2 * x + C.r)
        ((C.u : ℚ) ^ 3 * y + (C.u : ℚ) ^ 2 * C.s * x + C.t) =
      (C.u : ℚ) ^ 3 * (C • W).toAffine.polynomialY.evalEval x y := by
  simp only [WeierstrassCurve.Affine.evalEval_polynomialY, WeierstrassCurve.variableChange_a₁,
    WeierstrassCurve.variableChange_a₃, Units.val_inv_eq_inv_val]
  field

private lemma vc_polynomialX (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ)
    (x y : ℚ) :
    W.toAffine.polynomialX.evalEval ((C.u : ℚ) ^ 2 * x + C.r)
        ((C.u : ℚ) ^ 3 * y + (C.u : ℚ) ^ 2 * C.s * x + C.t) =
      (C.u : ℚ) ^ 4 * (C • W).toAffine.polynomialX.evalEval x y -
        C.s * ((C.u : ℚ) ^ 3 * (C • W).toAffine.polynomialY.evalEval x y) := by
  simp only [WeierstrassCurve.Affine.evalEval_polynomialX,
    WeierstrassCurve.Affine.evalEval_polynomialY, WeierstrassCurve.variableChange_a₁,
    WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
    WeierstrassCurve.variableChange_a₄, Units.val_inv_eq_inv_val]
  field

private lemma vc_nonsingular (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ)
    (x y : ℚ) :
    W.toAffine.Nonsingular ((C.u : ℚ) ^ 2 * x + C.r)
        ((C.u : ℚ) ^ 3 * y + (C.u : ℚ) ^ 2 * C.s * x + C.t) ↔
      (C • W).toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.Nonsingular, WeierstrassCurve.Affine.Nonsingular,
    vc_equation W C, vc_polynomialX W C, vc_polynomialY W C]
  apply and_congr_right
  intro _
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  constructor
  · rintro (hx | hy)
    · by_cases hY : (C • W).toAffine.polynomialY.evalEval x y = 0
      · left
        intro hX
        apply hx
        rw [hY, mul_zero, mul_zero, sub_zero, hX, mul_zero]
      · exact Or.inr hY
    · exact Or.inr fun hY ↦ hy (mul_eq_zero.mpr <| Or.inr hY)
  · rintro (hx | hy)
    · by_cases hY : (C • W).toAffine.polynomialY.evalEval x y = 0
      · left
        rw [hY, mul_zero, mul_zero, sub_zero]
        exact mul_ne_zero (pow_ne_zero 4 hu) hx
      · exact Or.inr (mul_ne_zero (pow_ne_zero 3 hu) hY)
    · exact Or.inr (mul_ne_zero (pow_ne_zero 3 hu) hy)

private lemma pt_some_eq_some (W : WeierstrassCurve ℚ) {x₁ x₂ y₁ y₂ : ℚ}
    (hx : x₁ = x₂) (hy : y₁ = y₂)
    {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂} :
    (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ : W.toAffine.Point) =
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := by
  subst hx hy
  rfl

private def vcMapFun (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ) :
    (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some ((C.u : ℚ) ^ 2 * x + C.r)
      ((C.u : ℚ) ^ 3 * y + (C.u : ℚ) ^ 2 * C.s * x + C.t)
      ((vc_nonsingular W C x y).mpr h)

private lemma vcMapFun_injective (W : WeierstrassCurve ℚ)
    (C : WeierstrassCurve.VariableChange ℚ) :
    Function.Injective (vcMapFun W C) := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [vcMapFun] at h
  · simp [vcMapFun] at h
  · dsimp only [vcMapFun] at h
    injection h with hX hY
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
    exact pt_some_eq_some (C • W) hx
      (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY - (C.u : ℚ) ^ 2 * C.s * hx))

private def vcEquivOfEq {V V' : WeierstrassCurve ℚ} (h : V = V') :
    V.toAffine.Point ≃+ V'.toAffine.Point := by
  subst h
  exact AddEquiv.refl _

private lemma vcEquivOfEq_zero {V V' : WeierstrassCurve ℚ} (h : V = V') :
    vcEquivOfEq h WeierstrassCurve.Affine.Point.zero = WeierstrassCurve.Affine.Point.zero := by
  subst h
  rfl

private lemma vcEquivOfEq_some {V V' : WeierstrassCurve ℚ} (h : V = V') {x y : ℚ}
    (hns : V.toAffine.Nonsingular x y) :
    vcEquivOfEq h (WeierstrassCurve.Affine.Point.some x y hns) =
      WeierstrassCurve.Affine.Point.some x y (h ▸ hns) := by
  subst h
  rfl

private def vcEquiv (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ) :
    (C • W).toAffine.Point ≃+ W.toAffine.Point :=
  have hright : ∀ P, vcMapFun W C
      (vcMapFun (C • W) C⁻¹ (vcEquivOfEq (inv_smul_smul C W).symm P)) = P := by
    have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
    rintro (_ | ⟨X, Y, h⟩)
    · rw [vcEquivOfEq_zero]
      rfl
    · rw [vcEquivOfEq_some]
      dsimp only [vcMapFun]
      refine pt_some_eq_some W ?_ ?_ <;>
        (simp only [WeierstrassCurve.VariableChange.inv_def, Units.val_inv_eq_inv_val]; field)
  { toFun := vcMapFun W C
    invFun := fun P ↦ vcMapFun (C • W) C⁻¹ (vcEquivOfEq (inv_smul_smul C W).symm P)
    left_inv := Function.RightInverse.leftInverse_of_injective hright
      (vcMapFun_injective W C)
    right_inv := hright
    map_add' := by
      rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
      any_goals rfl
      dsimp only [vcMapFun]
      have e₁ : (C • W).toAffine.Equation x₁ y₁ := h₁.left
      have e₂ : (C • W).toAffine.Equation x₂ y₂ := h₂.left
      by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        refine (WeierstrassCurve.Affine.Point.add_of_Y_eq ?_ ?_).symm
        · rw [hxy.1]
        · rw [vc_negY, hxy.2, hxy.1]
      · rw [WeierstrassCurve.Affine.Point.add_some hxy]
        dsimp only [vcMapFun]
        rw [WeierstrassCurve.Affine.Point.add_some (vc_negY_ne W C hxy)]
        simp only [vc_slope W C e₁ e₂ hxy, vc_addX, vc_addY] }

private def curve3 (a B : ℚ) : WeierstrassCurve ℚ :=
  ⟨a, 0, B, 0, 0⟩

private lemma curve3_Δ (a B : ℚ) :
    (curve3 a B).Δ = B ^ 3 * (a ^ 3 - 27 * B) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, curve3]
  ring

private lemma a2_eq_zero_of_three_origin
    (W : WeierstrassCurve ℚ) (ha₄ : W.a₄ = 0) (ha₃ : W.a₃ ≠ 0)
    (h00 : W.toAffine.Nonsingular 0 0)
    (htriple :
      WeierstrassCurve.Affine.Point.some 0 0 h00 +
          WeierstrassCurve.Affine.Point.some 0 0 h00 +
          WeierstrassCurve.Affine.Point.some 0 0 h00 = 0) :
    W.a₂ = 0 := by
  have hvertical : (0 : ℚ) ≠ W.toAffine.negY 0 0 := by
    simp only [WeierstrassCurve.Affine.negY]
    intro h
    apply ha₃
    linarith
  have hslope : W.toAffine.slope 0 0 0 0 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hvertical]
    simp only [WeierstrassCurve.Affine.negY, ha₄]
    ring_nf
  have hdouble :
      WeierstrassCurve.Affine.Point.some 0 0 h00 +
          WeierstrassCurve.Affine.Point.some 0 0 h00 =
        -WeierstrassCurve.Affine.Point.some 0 0 h00 := by
    rw [← add_eq_zero_iff_eq_neg]
    exact htriple
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne' hvertical,
    WeierstrassCurve.Affine.Point.neg_some] at hdouble
  have hx :=
    (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hdouble |>.1
  rw [WeierstrassCurve.Affine.addX, hslope] at hx
  linarith [hx]

private lemma exists_curve3
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (T : W.toAffine.Point) (hT0 : T ≠ 0) (hT3 : T + T + T = 0) :
    ∃ (a B : ℚ) (_ : B ≠ 0) (_ : a ^ 3 - 27 * B ≠ 0)
      (h00 : (curve3 a B).toAffine.Nonsingular 0 0)
      (e : W.toAffine.Point ≃+ (curve3 a B).toAffine.Point),
      e T = WeierstrassCurve.Affine.Point.some 0 0 h00 := by
  have hT2 : T + T ≠ 0 := by
    intro h2
    apply hT0
    calc
      T = T + T + T - (T + T) := by abel
      _ = 0 := by rw [hT3, h2, sub_zero]
  obtain ⟨X, Y, hns, hTxy⟩ :
      ∃ (X Y : ℚ) (h : W.toAffine.Nonsingular X Y),
        T = WeierstrassCurve.Affine.Point.some X Y h := by
    rcases hcase : T with _ | ⟨X, Y, h⟩
    · exact absurd (by rw [hcase]; rfl) hT0
    · exact ⟨X, Y, h, rfl⟩
  have hnotvertical : Y ≠ W.toAffine.negY X Y := fun h ↦
    hT2 (by
      rw [hTxy]
      exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq h)
  have hden : W.a₃ + X * W.a₁ + 2 * Y ≠ 0 := by
    intro h
    apply hnotvertical
    rw [WeierstrassCurve.Affine.negY]
    linarith
  set s : ℚ := (W.a₄ + 2 * X * W.a₂ - Y * W.a₁ + 3 * X ^ 2) / (W.a₃ + X * W.a₁ + 2 * Y) with hs
  set C₁ : WeierstrassCurve.VariableChange ℚ := ⟨1, X, s, Y⟩ with hC₁
  have hC₁a₃ : (C₁ • W).a₃ = W.a₃ + X * W.a₁ + 2 * Y := by
    rw [WeierstrassCurve.variableChange_a₃, hC₁]
    simp
  have hC₁a₄ : (C₁ • W).a₄ = 0 := by
    rw [WeierstrassCurve.variableChange_a₄, hC₁]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    rw [hs]
    field_simp
    ring
  have hC₁a₆ : (C₁ • W).a₆ = 0 := by
    have heq := hns.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    rw [WeierstrassCurve.variableChange_a₆, hC₁]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    linear_combination -heq
  have hC₁a₃ne : (C₁ • W).a₃ ≠ 0 := by
    rw [hC₁a₃]
    exact hden
  have h00₁ : (C₁ • W).toAffine.Nonsingular 0 0 :=
    WeierstrassCurve.Affine.nonsingular_zero.mpr ⟨hC₁a₆, Or.inl hC₁a₃ne⟩
  have hmap₁ : vcEquiv W C₁ (WeierstrassCurve.Affine.Point.some 0 0 h00₁) = T := by
    rw [hTxy]
    exact pt_some_eq_some W (by simp [hC₁]) (by simp [hC₁])
  have htriple₁ :
      WeierstrassCurve.Affine.Point.some 0 0 h00₁ +
          WeierstrassCurve.Affine.Point.some 0 0 h00₁ +
          WeierstrassCurve.Affine.Point.some 0 0 h00₁ = 0 := by
    have h := congrArg (vcEquiv W C₁).symm hT3
    rw [map_add, map_add, map_zero] at h
    have hpre : (vcEquiv W C₁).symm T = WeierstrassCurve.Affine.Point.some 0 0 h00₁ := by
      rw [← hmap₁]
      exact (vcEquiv W C₁).symm_apply_apply _
    rwa [hpre] at h
  have hC₁a₂ : (C₁ • W).a₂ = 0 :=
    a2_eq_zero_of_three_origin (C₁ • W) hC₁a₄ hC₁a₃ne h00₁ htriple₁
  have hcurve : C₁ • W = curve3 (C₁ • W).a₁ (C₁ • W).a₃ := by
    ext <;> simp [curve3, hC₁a₂, hC₁a₄, hC₁a₆]
  have hΔ : W.Δ = (curve3 (C₁ • W).a₁ (C₁ • W).a₃).Δ := by
    rw [← hcurve, WeierstrassCurve.variableChange_Δ, hC₁]
    simp
  have hΔne : (curve3 (C₁ • W).a₁ (C₁ • W).a₃).Δ ≠ 0 := by
    rw [← hΔ]
    exact W.isUnit_Δ.ne_zero
  have haB : (C₁ • W).a₁ ^ 3 - 27 * (C₁ • W).a₃ ≠ 0 := by
    rw [curve3_Δ] at hΔne
    exact right_ne_zero_of_mul hΔne
  refine ⟨(C₁ • W).a₁, (C₁ • W).a₃, hC₁a₃ne, haB, hcurve ▸ h00₁,
    (vcEquiv W C₁).symm.trans (vcEquivOfEq hcurve), ?_⟩
  have hfirst : (vcEquiv W C₁).symm T = WeierstrassCurve.Affine.Point.some 0 0 h00₁ := by
    rw [← hmap₁]
    exact (vcEquiv W C₁).symm_apply_apply _
  simp only [AddEquiv.trans_apply, hfirst, vcEquivOfEq_some]

private def curve3Prime (a B : ℚ) : WeierstrassCurve ℚ :=
  ⟨a, 0, B, -5 * a * B, -a ^ 3 * B - 7 * B ^ 2⟩

private lemma curve3Prime_Δ (a B : ℚ) :
    (curve3Prime a B).Δ = B * (a ^ 3 - 27 * B) ^ 3 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, curve3Prime]
  ring

private def phiX (a B x : ℚ) : ℚ :=
  (x ^ 3 + a * B * x + B ^ 2) / x ^ 2

private def phiY (a B x y : ℚ) : ℚ :=
  (x ^ 3 * y - a ^ 2 * B * x ^ 2 - a * B * x * y - 2 * a * B ^ 2 * x - 2 * B ^ 2 * y - B ^ 3) /
    x ^ 3

private lemma phi_equation (a B x y : ℚ) (hx : x ≠ 0)
    (heq : (curve3 a B).toAffine.Equation x y) :
    (curve3Prime a B).toAffine.Equation (phiX a B x) (phiY a B x y) := by
  rw [WeierstrassCurve.Affine.equation_iff] at heq ⊢
  simp only [curve3, curve3Prime, phiX, phiY] at heq ⊢
  field_simp [hx]
  linear_combination
    (x ^ 6 - 2 * a * B * x ^ 4 - 4 * B ^ 2 * x ^ 3 + a ^ 2 * B ^ 2 * x ^ 2 +
      4 * a * B ^ 3 * x + 4 * B ^ 4) * heq

private lemma phi_nonsingular (a B x y : ℚ) (hΔ' : (curve3Prime a B).Δ ≠ 0) (hx : x ≠ 0)
    (heq : (curve3 a B).toAffine.Equation x y) :
    (curve3Prime a B).toAffine.Nonsingular (phiX a B x) (phiY a B x y) :=
  ((curve3Prime a B).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ').mp
    (phi_equation a B x y hx heq)

private def phiFun (a B : ℚ) (hΔ' : (curve3Prime a B).Δ ≠ 0) :
    (curve3 a B).toAffine.Point → (curve3Prime a B).toAffine.Point
  | .zero => 0
  | .some x y h =>
      if hx : x = 0 then 0
      else WeierstrassCurve.Affine.Point.some (phiX a B x) (phiY a B x y)
        (phi_nonsingular a B x y hΔ' hx h.1)

private lemma curve3_y_ne_zero (a B x y : ℚ) (hx : x ≠ 0)
    (heq : (curve3 a B).toAffine.Equation x y) : y ≠ 0 := by
  intro hy
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [curve3, hy, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add] at heq
  exact pow_ne_zero 3 hx (by linear_combination -heq)

private lemma curve3_three_T (a B : ℚ) (hB : B ≠ 0)
    (h00 : (curve3 a B).toAffine.Nonsingular 0 0) :
    let T : (curve3 a B).toAffine.Point := WeierstrassCurve.Affine.Point.some 0 0 h00
    T + T = -T := by
  intro T
  have hvert : (0 : ℚ) ≠ (curve3 a B).toAffine.negY 0 0 := by
    simp only [WeierstrassCurve.Affine.negY, curve3]
    intro h
    apply hB
    linarith
  have hslope : (curve3 a B).toAffine.slope 0 0 0 0 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hvert]
    simp only [WeierstrassCurve.Affine.negY, curve3]
    ring_nf
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne' hvert]
  congr 1
  refine pt_some_eq_some (curve3 a B) ?_ ?_
  · rw [WeierstrassCurve.Affine.addX, hslope]
    simp [curve3]
  · rw [WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, hslope]
    simp [curve3]

private lemma curve3_x_eq_zero (a B y : ℚ) (h : (curve3 a B).toAffine.Nonsingular 0 y)
    (h00 : (curve3 a B).toAffine.Nonsingular 0 0) :
    WeierstrassCurve.Affine.Point.some 0 y h = WeierstrassCurve.Affine.Point.some 0 0 h00 ∨
      WeierstrassCurve.Affine.Point.some 0 y h = -WeierstrassCurve.Affine.Point.some 0 0 h00 := by
  exact (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := h) (h₂ := h00)).mp rfl

private lemma phiFun_neg (a B : ℚ) (hΔ' : (curve3Prime a B).Δ ≠ 0)
    (R : (curve3 a B).toAffine.Point) :
    phiFun a B hΔ' (-R) = -phiFun a B hΔ' R := by
  rcases R with _ | ⟨x, y, h⟩
  · rfl
  · rw [WeierstrassCurve.Affine.Point.neg_some]
    dsimp only [phiFun]
    split_ifs with hx
    · exact neg_zero.symm
    · rw [WeierstrassCurve.Affine.Point.neg_some]
      refine pt_some_eq_some (curve3Prime a B) rfl ?_
      simp only [WeierstrassCurve.Affine.negY, curve3, curve3Prime, phiX, phiY]
      field_simp [hx]
      ring

private lemma curve3_add_T (a B x y : ℚ) (hx : x ≠ 0)
    (h : (curve3 a B).toAffine.Nonsingular x y)
    (h00 : (curve3 a B).toAffine.Nonsingular 0 0) :
    ∃ hT : (curve3 a B).toAffine.Nonsingular (-B * y / x ^ 2) (-B ^ 2 * y / x ^ 3),
      WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some (-B * y / x ^ 2) (-B ^ 2 * y / x ^ 3) hT := by
  have heq := h.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [curve3] at heq
  have hslope : (curve3 a B).toAffine.slope x 0 y 0 = y / x := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    ring
  have hxT : (curve3 a B).toAffine.addX x 0 ((curve3 a B).toAffine.slope x 0 y 0) =
      -B * y / x ^ 2 := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addX, curve3]
    field_simp [hx]
    linear_combination heq
  have hyT : (curve3 a B).toAffine.addY x 0 y ((curve3 a B).toAffine.slope x 0 y 0) =
      -B ^ 2 * y / x ^ 3 := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hxT, hslope]
    simp only [WeierstrassCurve.Affine.negY, curve3]
    field_simp [hx]
    linear_combination B * heq
  have hns : (curve3 a B).toAffine.Nonsingular (-B * y / x ^ 2) (-B ^ 2 * y / x ^ 3) := by
    have hn := WeierstrassCurve.Affine.nonsingular_add h h00 (fun hp ↦ hx hp.1)
    rwa [hxT, hyT] at hn
  refine ⟨hns, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  exact pt_some_eq_some (curve3 a B) hxT hyT

private lemma phiFun_add_T (a B : ℚ) (hB : B ≠ 0) (hΔ' : (curve3Prime a B).Δ ≠ 0)
    (h00 : (curve3 a B).toAffine.Nonsingular 0 0) (R : (curve3 a B).toAffine.Point) :
    phiFun a B hΔ' (R + WeierstrassCurve.Affine.Point.some 0 0 h00) = phiFun a B hΔ' R := by
  let T : (curve3 a B).toAffine.Point := WeierstrassCurve.Affine.Point.some 0 0 h00
  have hTT : T + T = -T := curve3_three_T a B hB h00
  rcases R with _ | ⟨x, y, h⟩
  · change phiFun a B hΔ' (0 + T) = phiFun a B hΔ' 0
    rw [zero_add]
    simp [phiFun, T]
  · by_cases hx : x = 0
    · subst hx
      rcases curve3_x_eq_zero a B y h h00 with hR | hR
      · rw [hR]
        change phiFun a B hΔ' (T + T) = phiFun a B hΔ' T
        rw [hTT, phiFun_neg]
        simp [phiFun, T]
      · rw [hR]
        change phiFun a B hΔ' (-T + T) = phiFun a B hΔ' (-T)
        rw [neg_add_cancel, phiFun_neg]
        simp [phiFun, T]
    · obtain ⟨hT, hsum⟩ := curve3_add_T a B x y hx h h00
      have hy : y ≠ 0 := curve3_y_ne_zero a B x y hx h.1
      have hxT : -B * y / x ^ 2 ≠ 0 :=
        div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hB) hy) (pow_ne_zero 2 hx)
      have heq := h.1
      rw [WeierstrassCurve.Affine.equation_iff] at heq
      simp only [curve3] at heq
      rw [hsum]
      dsimp only [phiFun]
      rw [dite_eq_right hxT, dite_eq_right hx]
      refine pt_some_eq_some (curve3Prime a B) ?_ ?_
      · simp only [phiX]
        field_simp [hB, hx, hy]
        linear_combination -(x ^ 3 + B * y) * heq
      · simp only [phiY]
        field_simp [hB, hx, hy]
        linear_combination
          -(x ^ 6 - a * x ^ 4 * y - B * x ^ 3 * y - a * B * x * y ^ 2 +
            x ^ 3 * y ^ 2 - B ^ 2 * y ^ 2) * heq

private lemma phiFun_sub_T (a B : ℚ) (hB : B ≠ 0) (hΔ' : (curve3Prime a B).Δ ≠ 0)
    (h00 : (curve3 a B).toAffine.Nonsingular 0 0) (R : (curve3 a B).toAffine.Point) :
    phiFun a B hΔ' (R + -WeierstrassCurve.Affine.Point.some 0 0 h00) = phiFun a B hΔ' R := by
  have hTT := curve3_three_T a B hB h00
  rw [← hTT, ← add_assoc, phiFun_add_T a B hB hΔ' h00, phiFun_add_T a B hB hΔ' h00]

private def isogM (a B m k : ℚ) : ℚ :=
  (B ^ 2 * m - a * B * k + B * m * k + m * k ^ 2) / (k * (k + B))

private def isogK (a B m k : ℚ) : ℚ :=
  (-a * B ^ 2 * m ^ 2 - B ^ 2 * m ^ 3 + a ^ 2 * B * m * k + a * B * m ^ 2 * k -
    B ^ 3 - 2 * B ^ 2 * k + B * k ^ 2 + k ^ 3) / (k * (k + B))

private lemma phiY_eq_line (a B x m k : ℚ) (hx : x ≠ 0) (hk : k ≠ 0) (hkB : k + B ≠ 0)
    (heq : (curve3 a B).toAffine.Equation x (m * x + k)) :
    phiY a B x (m * x + k) = isogM a B m k * phiX a B x + isogK a B m k := by
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [curve3] at heq
  simp only [phiX, phiY, isogM, isogK]
  field_simp [hx, hk, hkB]
  linear_combination (B ^ 2 * x * m - a * B * x * k - B ^ 3 - 2 * B ^ 2 * k) * heq

private lemma phiX_sum_eq (a B m k x₁ x₂ x₃ : ℚ)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0) (hk : k ≠ 0) (hkB : k + B ≠ 0)
    (he₁ : x₁ + x₂ + x₃ = m ^ 2 + a * m)
    (he₂ : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = -(2 * m * k + a * k + B * m))
    (he₃ : x₁ * x₂ * x₃ = k * (k + B)) :
    phiX a B x₁ + phiX a B x₂ + phiX a B x₃ = isogM a B m k * (isogM a B m k + a) := by
  have h1 : phiX a B x₁ + phiX a B x₂ + phiX a B x₃ =
      (x₁ + x₂ + x₃) +
        a * B * ((x₁ * x₂ + x₂ * x₃ + x₃ * x₁) / (x₁ * x₂ * x₃)) +
        B ^ 2 * (((x₁ * x₂ + x₂ * x₃ + x₃ * x₁) ^ 2 -
          2 * (x₁ + x₂ + x₃) * (x₁ * x₂ * x₃)) / (x₁ * x₂ * x₃) ^ 2) := by
    simp only [phiX]
    field_simp [hx₁, hx₂, hx₃]
    ring
  rw [h1, he₁, he₂, he₃]
  simp only [isogM]
  field_simp [hk, hkB]
  ring

private lemma phiFun_add_self (a B : ℚ) (hB : B ≠ 0) (hΔ' : (curve3Prime a B).Δ ≠ 0)
    (h00 : (curve3 a B).toAffine.Nonsingular 0 0) (R : (curve3 a B).toAffine.Point) :
    phiFun a B hΔ' (R + R) = phiFun a B hΔ' R + phiFun a B hΔ' R := by
  rcases R with _ | ⟨x, y, h⟩
  · rfl
  · by_cases hx : x = 0
    · subst hx
      rcases curve3_x_eq_zero a B y h h00 with hR | hR
      · rw [hR, curve3_three_T a B hB h00, phiFun_neg]
        simp [phiFun]
      · rw [hR, ← neg_add, curve3_three_T a B hB h00, neg_neg, phiFun_neg]
        simp [phiFun]
    · set d : ℚ := 2 * y + a * x + B with hd_def
      set q : ℚ := x ^ 3 - a * B * x - 2 * B ^ 2 with hq_def
      have heq := h.1
      rw [WeierstrassCurve.Affine.equation_iff] at heq
      simp only [curve3] at heq
      have h2Y : 2 * phiY a B x y + a * phiX a B x + B = d * q / x ^ 3 := by
        simp only [phiX, phiY, hd_def, hq_def]
        field_simp [hx]
        ring
      by_cases hd : d = 0
      · have hy : y = (curve3 a B).toAffine.negY x y := by
          simp only [WeierstrassCurve.Affine.negY, curve3]
          linear_combination hd
        have hy' : phiY a B x y = (curve3Prime a B).toAffine.negY (phiX a B x) (phiY a B x y) := by
          simp only [WeierstrassCurve.Affine.negY, curve3Prime]
          rw [hd, zero_mul, zero_div] at h2Y
          linear_combination h2Y
        rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy]
        dsimp only [phiFun]
        rw [dite_eq_right hx, WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy']
      · have hyn : y ≠ (curve3 a B).toAffine.negY x y := by
          intro hyn
          apply hd
          simp only [WeierstrassCurve.Affine.negY, curve3] at hyn
          linear_combination hyn
        set m : ℚ := (curve3 a B).toAffine.slope x x y y with hm_def
        have hm : m = (3 * x ^ 2 - a * y) / d := by
          rw [hm_def, WeierstrassCurve.Affine.slope_of_Y_ne rfl hyn]
          simp only [WeierstrassCurve.Affine.negY, curve3, hd_def]
          field_simp [hd]
          ring
        set x₃ : ℚ := (curve3 a B).toAffine.addX x x m with hx₃_def
        have hx₃_eq : x₃ = x * q / d ^ 2 := by
          rw [hx₃_def, hm]
          simp only [WeierstrassCurve.Affine.addX, curve3]
          field_simp [hd]
          rw [hd_def, hq_def]
          linear_combination -(a ^ 2 + 8 * x) * heq
        by_cases hq : q = 0
        · have hx₃0 : x₃ = 0 := by rw [hx₃_eq, hq]; ring
          have hy' : phiY a B x y =
              (curve3Prime a B).toAffine.negY (phiX a B x) (phiY a B x y) := by
            simp only [WeierstrassCurve.Affine.negY, curve3Prime]
            rw [hq, mul_zero, zero_div] at h2Y
            linear_combination h2Y
          rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyn]
          dsimp only [phiFun]
          rw [dite_eq_left hx₃0, dite_eq_right hx, WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy']
        · have hx₃_ne : x₃ ≠ 0 := by
            rw [hx₃_eq]
            exact div_ne_zero (mul_ne_zero hx hq) (pow_ne_zero 2 hd)
          have h2Y_ne : 2 * phiY a B x y + a * phiX a B x + B ≠ 0 := by
            rw [h2Y]
            exact div_ne_zero (mul_ne_zero hd hq) (pow_ne_zero 3 hx)
          have hy'n : phiY a B x y ≠
              (curve3Prime a B).toAffine.negY (phiX a B x) (phiY a B x y) := by
            intro hyn'
            apply h2Y_ne
            simp only [WeierstrassCurve.Affine.negY, curve3Prime] at hyn'
            linear_combination hyn'
          set k : ℚ := y - m * x with hk_def
          have hk1 : k = (-x ^ 3 - B * y) / d := by
            rw [hk_def, hm]
            field_simp [hd]
            linear_combination 2 * heq
          have hkkB : k * (k + B) = x ^ 3 * q / d ^ 2 := by
            rw [hk1, hq_def]
            field_simp [hd]
            linear_combination -B ^ 2 * heq
          have hkkB_ne : k * (k + B) ≠ 0 := by
            rw [hkkB]
            exact div_ne_zero (mul_ne_zero (pow_ne_zero 3 hx) hq) (pow_ne_zero 2 hd)
          have hk_ne : k ≠ 0 := left_ne_zero_of_mul hkkB_ne
          have hkB_ne : k + B ≠ 0 := right_ne_zero_of_mul hkkB_ne
          have hM_eq : (curve3Prime a B).toAffine.slope (phiX a B x) (phiX a B x)
              (phiY a B x y) (phiY a B x y) = isogM a B m k := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy'n]
            have hden' : phiY a B x y -
                (curve3Prime a B).toAffine.negY (phiX a B x) (phiY a B x y) = d * q / x ^ 3 := by
              rw [← h2Y]
              simp only [WeierstrassCurve.Affine.negY, curve3Prime]
              ring
            have hnum : (B ^ 2 * m - a * B * k + B * m * k + m * k ^ 2) * d ^ 3 =
                (3 * phiX a B x ^ 2 - 5 * a * B - a * phiY a B x y) * x ^ 6 := by
              rw [hk1, hm]
              simp only [phiX, phiY]
              field_simp [hx, hd]
              rw [hd_def]
              linear_combination B * (4 * a * x ^ 3 + 9 * B * x ^ 2 + a * B * y) * heq
            rw [hden']
            simp only [isogM, hkkB, curve3Prime]
            field_simp [hx, hd, hq]
            linear_combination -hnum
          have he₁ : x + x + x₃ = m ^ 2 + a * m := by
            rw [hx₃_def]
            simp only [WeierstrassCurve.Affine.addX, curve3]
            ring
          have he₂ : x * x + x * x₃ + x₃ * x = -(2 * m * k + a * k + B * m) := by
            rw [hx₃_def, hk_def]
            simp only [WeierstrassCurve.Affine.addX, curve3]
            rw [hm]
            field_simp [hd]
            ring
          have he₃ : x * x * x₃ = k * (k + B) := by
            rw [hx₃_eq, hkkB]
            ring
          have hphiX_sum := phiX_sum_eq a B m k x x x₃ hx hx hx₃_ne hk_ne hkB_ne he₁ he₂ he₃
          have haddX' : (curve3Prime a B).toAffine.addX (phiX a B x) (phiX a B x)
              (isogM a B m k) = phiX a B x₃ := by
            simp only [WeierstrassCurve.Affine.addX, curve3Prime]
            linear_combination -hphiX_sum
          have heq_x : (curve3 a B).toAffine.Equation x (m * x + k) := by
            have : m * x + k = y := by rw [hk_def]; ring
            rw [this]
            exact h.1
          have hnegAdd_eq : (curve3 a B).toAffine.negAddY x x y m = m * x₃ + k := by
            simp only [WeierstrassCurve.Affine.negAddY, hx₃_def, hk_def]
            ring
          have hnegAdd_ns := WeierstrassCurve.Affine.nonsingular_negAdd h h
            (fun hp ↦ hyn hp.2)
          have heq_x3 : (curve3 a B).toAffine.Equation x₃ (m * x₃ + k) := by
            have := hnegAdd_ns.1
            rwa [← hx₃_def, ← hm_def, hnegAdd_eq] at this
          have hline1 := phiY_eq_line a B x m k hx hk_ne hkB_ne heq_x
          have hline3 := phiY_eq_line a B x₃ m k hx₃_ne hk_ne hkB_ne heq_x3
          have hmxk : m * x + k = y := by rw [hk_def]; ring
          rw [hmxk] at hline1
          have hphiY_negAdd : phiY a B x₃ (m * x₃ + k) =
              (curve3Prime a B).toAffine.negAddY (phiX a B x) (phiX a B x)
                (phiY a B x y) (isogM a B m k) := by
            simp only [WeierstrassCurve.Affine.negAddY, haddX']
            linear_combination hline3 - hline1
          have hphiY_addY : phiY a B x₃ ((curve3 a B).toAffine.addY x x y m) =
              (curve3Prime a B).toAffine.addY (phiX a B x) (phiX a B x)
                (phiY a B x y) (isogM a B m k) := by
            have haddY_def : (curve3 a B).toAffine.addY x x y m =
                (curve3 a B).toAffine.negY x₃ (m * x₃ + k) := by
              rw [WeierstrassCurve.Affine.addY, ← hx₃_def, hnegAdd_eq]
            rw [haddY_def, WeierstrassCurve.Affine.addY, haddX', ← hphiY_negAdd]
            simp only [WeierstrassCurve.Affine.negY, curve3, curve3Prime, phiX, phiY]
            field_simp [hx₃_ne]
            ring
          rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyn]
          dsimp only [phiFun]
          rw [dite_eq_right hx₃_ne, dite_eq_right hx,
            WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy'n]
          refine pt_some_eq_some (curve3Prime a B) ?_ ?_
          · rw [hM_eq, haddX']
          · rw [hM_eq, hphiY_addY]

private lemma phiX_fiber_eq (a B x₁ y₁ x₂ : ℚ) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (heq₁ : (curve3 a B).toAffine.Equation x₁ y₁) (hpx : phiX a B x₁ = phiX a B x₂) :
    x₂ = x₁ ∨ x₂ = -B * y₁ / x₁ ^ 2 ∨ x₂ = B * (y₁ + a * x₁ + B) / x₁ ^ 2 := by
  rw [WeierstrassCurve.Affine.equation_iff] at heq₁
  simp only [curve3] at heq₁
  have hprod : (x₁ - x₂) * (x₂ - -B * y₁ / x₁ ^ 2) * (x₂ - B * (y₁ + a * x₁ + B) / x₁ ^ 2) = 0 := by
    have hsub : phiX a B x₁ - phiX a B x₂ = 0 := sub_eq_zero.mpr hpx
    simp only [phiX] at hsub
    field_simp [hx₁, hx₂] at hsub ⊢
    linear_combination x₁ ^ 2 * hsub - (x₁ - x₂) * B ^ 2 * heq₁
  rcases mul_eq_zero.mp hprod with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

private lemma phiFun_add (a B : ℚ) (hB : B ≠ 0) (hΔ' : (curve3Prime a B).Δ ≠ 0)
    (h00 : (curve3 a B).toAffine.Nonsingular 0 0) (R₁ R₂ : (curve3 a B).toAffine.Point) :
    phiFun a B hΔ' (R₁ + R₂) = phiFun a B hΔ' R₁ + phiFun a B hΔ' R₂ := by
  let T : (curve3 a B).toAffine.Point := WeierstrassCurve.Affine.Point.some 0 0 h00
  rcases R₁ with _ | ⟨x₁, y₁, h₁⟩
  · change phiFun a B hΔ' (0 + R₂) = 0 + phiFun a B hΔ' R₂
    rw [zero_add, zero_add]
  rcases R₂ with _ | ⟨x₂, y₂, h₂⟩
  · change phiFun a B hΔ' (_ + 0) = _ + 0
    rw [add_zero, add_zero]
  by_cases hx₁ : x₁ = 0
  · subst hx₁
    have hphi1 : phiFun a B hΔ' (WeierstrassCurve.Affine.Point.some 0 y₁ h₁) = 0 := by
      simp [phiFun]
    rw [hphi1, zero_add]
    rcases curve3_x_eq_zero a B y₁ h₁ h00 with hR₁ | hR₁
    · rw [hR₁, add_comm]
      exact phiFun_add_T a B hB hΔ' h00 _
    · rw [hR₁, add_comm]
      exact phiFun_sub_T a B hB hΔ' h00 _
  by_cases hx₂ : x₂ = 0
  · subst hx₂
    have hphi2 : phiFun a B hΔ' (WeierstrassCurve.Affine.Point.some 0 y₂ h₂) = 0 := by
      simp [phiFun]
    rw [hphi2, add_zero]
    rcases curve3_x_eq_zero a B y₂ h₂ h00 with hR₂ | hR₂
    · rw [hR₂]
      exact phiFun_add_T a B hB hΔ' h00 _
    · rw [hR₂]
      exact phiFun_sub_T a B hB hΔ' h00 _
  let P₁ : (curve3 a B).toAffine.Point := WeierstrassCurve.Affine.Point.some x₁ y₁ h₁
  let P₂ : (curve3 a B).toAffine.Point := WeierstrassCurve.Affine.Point.some x₂ y₂ h₂
  change phiFun a B hΔ' (P₁ + P₂) = phiFun a B hΔ' P₁ + phiFun a B hΔ' P₂
  by_cases hpx : phiX a B x₁ = phiX a B x₂
  · rcases phiX_fiber_eq a B x₁ y₁ x₂ hx₁ hx₂ h₁.1 hpx with hx_eq | hx_pT | hx_mT
    · rcases (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := h₂) (h₂ := h₁)).mp hx_eq with hP | hP
      · change P₂ = P₁ at hP
        rw [hP]
        exact phiFun_add_self a B hB hΔ' h00 P₁
      · change P₂ = -P₁ at hP
        rw [hP, add_neg_cancel, phiFun_neg, add_neg_cancel]
        rfl
    · obtain ⟨hT, hsumT⟩ := curve3_add_T a B x₁ y₁ hx₁ h₁ h00
      rcases (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := h₂) (h₂ := hT)).mp hx_pT with hP | hP
      · have hP2 : P₂ = P₁ + T := hP.trans hsumT.symm
        rw [hP2, ← add_assoc, phiFun_add_T a B hB hΔ' h00, phiFun_add_T a B hB hΔ' h00]
        exact phiFun_add_self a B hB hΔ' h00 P₁
      · have hP2 : P₂ = -(P₁ + T) := by
          dsimp only [P₁, P₂, T]
          rw [hP, ← hsumT]
        rw [hP2, phiFun_neg, phiFun_add_T a B hB hΔ' h00, add_neg_cancel]
        have hsum0 : P₁ + -(P₁ + T) = -T := by abel
        rw [hsum0, phiFun_neg]
        simp [phiFun, T]
    · have hneg1 : (curve3 a B).toAffine.Nonsingular x₁ (-y₁ - a * x₁ - B) :=
        WeierstrassCurve.Affine.nonsingular_neg x₁ y₁ |>.mpr h₁
      obtain ⟨hT, hsumT⟩ := curve3_add_T a B x₁ (-y₁ - a * x₁ - B) hx₁ hneg1 h00
      have hx_negT : -B * (-y₁ - a * x₁ - B) / x₁ ^ 2 = B * (y₁ + a * x₁ + B) / x₁ ^ 2 := by ring
      have hx_mT' : x₂ = -B * (-y₁ - a * x₁ - B) / x₁ ^ 2 := hx_mT.trans hx_negT.symm
      have hnegP1 : -P₁ = WeierstrassCurve.Affine.Point.some x₁ (-y₁ - a * x₁ - B) hneg1 := by
        change -WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ = _
        rw [WeierstrassCurve.Affine.Point.neg_some]
        exact pt_some_eq_some (curve3 a B) rfl rfl
      have hsumT' : -P₁ + T =
          WeierstrassCurve.Affine.Point.some (-B * (-y₁ - a * x₁ - B) / x₁ ^ 2)
            (-B ^ 2 * (-y₁ - a * x₁ - B) / x₁ ^ 3) hT := by
        rw [hnegP1]
        exact hsumT
      rcases (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := h₂) (h₂ := hT)).mp hx_mT' with hP | hP
      · have hP2 : P₂ = -P₁ + T := hP.trans hsumT'.symm
        rw [hP2, phiFun_add_T a B hB hΔ' h00, phiFun_neg, add_neg_cancel]
        have hsum0 : P₁ + (-P₁ + T) = T := by abel
        rw [hsum0]
        simp [phiFun, T]
      · have hP2 : P₂ = -(-P₁ + T) := by
          dsimp only [P₂]
          rw [hP, ← hsumT']
        have hP2' : P₂ = P₁ + -T := by rw [hP2]; abel
        rw [hP2', ← add_assoc, phiFun_sub_T a B hB hΔ' h00, phiFun_sub_T a B hB hΔ' h00]
        exact phiFun_add_self a B hB hΔ' h00 P₁
  · have hx₁₂ : x₁ ≠ x₂ := fun h ↦ hpx (by rw [h])
    set m : ℚ := (curve3 a B).toAffine.slope x₁ x₂ y₁ y₂ with hm_def
    have hm : m = (y₁ - y₂) / (x₁ - x₂) := WeierstrassCurve.Affine.slope_of_X_ne hx₁₂
    set k : ℚ := y₁ - m * x₁ with hk_def
    set x₃ : ℚ := (curve3 a B).toAffine.addX x₁ x₂ m with hx₃_def
    have hPsum : P₁ + P₂ = WeierstrassCurve.Affine.Point.some x₃
        ((curve3 a B).toAffine.addY x₁ x₂ y₁ m)
        (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun hp ↦ hx₁₂ hp.1)) :=
      WeierstrassCurve.Affine.Point.add_of_X_ne hx₁₂
    have hx₃_ne : x₃ ≠ 0 := by
      intro hx₃0
      apply hpx
      have hns3 := WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun hp ↦ hx₁₂ hp.1)
      have hns3' : (curve3 a B).toAffine.Nonsingular 0
          ((curve3 a B).toAffine.addY x₁ x₂ y₁ m) := hx₃0 ▸ hns3
      have hPsum0 : P₁ + P₂ = WeierstrassCurve.Affine.Point.some 0
          ((curve3 a B).toAffine.addY x₁ x₂ y₁ m) hns3' :=
        hPsum.trans (pt_some_eq_some (curve3 a B) hx₃0 rfl)
      have hneg_phi : phiFun a B hΔ' P₂ = -phiFun a B hΔ' P₁ := by
        rcases curve3_x_eq_zero a B _ hns3' h00 with h3 | h3
        · have hP2 : P₂ = -P₁ + T := by
            have := hPsum0.trans h3
            abel_nf at this ⊢
            exact eq_neg_add_of_add_eq this
          rw [hP2, phiFun_add_T a B hB hΔ' h00, phiFun_neg]
        · have hP2 : P₂ = -P₁ + -T := by
            have := hPsum0.trans h3
            abel_nf at this ⊢
            exact eq_neg_add_of_add_eq this
          rw [hP2, phiFun_sub_T a B hB hΔ' h00, phiFun_neg]
      dsimp only [phiFun, P₁, P₂] at hneg_phi
      rw [dite_eq_right hx₂, dite_eq_right hx₁, WeierstrassCurve.Affine.Point.neg_some] at hneg_phi
      exact ((WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hneg_phi).1.symm
    have hy1_eq : m * x₁ + k = y₁ := by rw [hk_def]; ring
    have hy2_eq : m * x₂ + k = y₂ := by
      rw [hk_def, hm]
      field_simp [sub_ne_zero.mpr hx₁₂]
      ring
    have heq1 : (curve3 a B).toAffine.Equation x₁ (m * x₁ + k) := by rw [hy1_eq]; exact h₁.1
    have heq2 : (curve3 a B).toAffine.Equation x₂ (m * x₂ + k) := by rw [hy2_eq]; exact h₂.1
    have heq1' := heq1
    have heq2' := heq2
    rw [WeierstrassCurve.Affine.equation_iff] at heq1' heq2'
    simp only [curve3] at heq1' heq2'
    have he₁ : x₁ + x₂ + x₃ = m ^ 2 + a * m := by
      rw [hx₃_def]
      simp only [WeierstrassCurve.Affine.addX, curve3]
      ring
    have he₂ : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = -(2 * m * k + a * k + B * m) := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hx₁₂)
      rw [hx₃_def]
      simp only [WeierstrassCurve.Affine.addX, curve3]
      linear_combination heq1' - heq2'
    have he₃ : x₁ * x₂ * x₃ = k * (k + B) := by
      linear_combination -heq1' + x₁ * he₂ - x₁ ^ 2 * he₁
    have hkkB_ne : k * (k + B) ≠ 0 := by
      rw [← he₃]
      exact mul_ne_zero (mul_ne_zero hx₁ hx₂) hx₃_ne
    have hk_ne : k ≠ 0 := left_ne_zero_of_mul hkkB_ne
    have hkB_ne : k + B ≠ 0 := right_ne_zero_of_mul hkkB_ne
    have hline1 := phiY_eq_line a B x₁ m k hx₁ hk_ne hkB_ne heq1
    have hline2 := phiY_eq_line a B x₂ m k hx₂ hk_ne hkB_ne heq2
    rw [hy1_eq] at hline1
    rw [hy2_eq] at hline2
    have hM_eq : (curve3Prime a B).toAffine.slope (phiX a B x₁) (phiX a B x₂)
        (phiY a B x₁ y₁) (phiY a B x₂ y₂) = isogM a B m k := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hpx, hline1, hline2]
      field_simp [sub_ne_zero.mpr hpx]
      ring
    have hphiX_sum := phiX_sum_eq a B m k x₁ x₂ x₃ hx₁ hx₂ hx₃_ne hk_ne hkB_ne he₁ he₂ he₃
    have haddX' : (curve3Prime a B).toAffine.addX (phiX a B x₁) (phiX a B x₂)
        (isogM a B m k) = phiX a B x₃ := by
      simp only [WeierstrassCurve.Affine.addX, curve3Prime]
      linear_combination -hphiX_sum
    have hnegAdd_eq : (curve3 a B).toAffine.negAddY x₁ x₂ y₁ m = m * x₃ + k := by
      simp only [WeierstrassCurve.Affine.negAddY, hx₃_def, hk_def]
      ring
    have hnegAdd_ns := WeierstrassCurve.Affine.nonsingular_negAdd h₁ h₂ (fun hp ↦ hx₁₂ hp.1)
    have heq3 : (curve3 a B).toAffine.Equation x₃ (m * x₃ + k) := by
      have := hnegAdd_ns.1
      rwa [← hx₃_def, ← hm_def, hnegAdd_eq] at this
    have hline3 := phiY_eq_line a B x₃ m k hx₃_ne hk_ne hkB_ne heq3
    have hphiY_negAdd : phiY a B x₃ (m * x₃ + k) =
        (curve3Prime a B).toAffine.negAddY (phiX a B x₁) (phiX a B x₂)
          (phiY a B x₁ y₁) (isogM a B m k) := by
      simp only [WeierstrassCurve.Affine.negAddY, haddX']
      linear_combination hline3 - hline1
    have hphiY_addY : phiY a B x₃ ((curve3 a B).toAffine.addY x₁ x₂ y₁ m) =
        (curve3Prime a B).toAffine.addY (phiX a B x₁) (phiX a B x₂)
          (phiY a B x₁ y₁) (isogM a B m k) := by
      have haddY_def : (curve3 a B).toAffine.addY x₁ x₂ y₁ m =
          (curve3 a B).toAffine.negY x₃ (m * x₃ + k) := by
        rw [WeierstrassCurve.Affine.addY, ← hx₃_def, hnegAdd_eq]
      rw [haddY_def, WeierstrassCurve.Affine.addY, haddX', ← hphiY_negAdd]
      simp only [WeierstrassCurve.Affine.negY, curve3, curve3Prime, phiX, phiY]
      field_simp [hx₃_ne]
      ring
    rw [hPsum]
    dsimp only [phiFun, P₁, P₂]
    rw [dite_eq_right hx₃_ne, dite_eq_right hx₁, dite_eq_right hx₂,
      WeierstrassCurve.Affine.Point.add_of_X_ne hpx]
    refine pt_some_eq_some (curve3Prime a B) ?_ ?_
    · rw [hM_eq, haddX']
    · rw [hM_eq, hphiY_addY]

private def phiHom (a B : ℚ) (hB : B ≠ 0) (hΔ' : (curve3Prime a B).Δ ≠ 0)
    (h00 : (curve3 a B).toAffine.Nonsingular 0 0) :
    (curve3 a B).toAffine.Point →+ (curve3Prime a B).toAffine.Point where
  toFun := phiFun a B hΔ'
  map_zero' := rfl
  map_add' := phiFun_add a B hB hΔ' h00

private lemma phiHom_apply (a B : ℚ) (hB : B ≠ 0) (hΔ' : (curve3Prime a B).Δ ≠ 0)
    (h00 : (curve3 a B).toAffine.Nonsingular 0 0) (R : (curve3 a B).toAffine.Point) :
    phiHom a B hB hΔ' h00 R = phiFun a B hΔ' R := rfl

private def tateCurve (b c : ℚ) : WeierstrassCurve ℚ :=
  ⟨1 - c, -b, -b, 0, 0⟩

private lemma three_origin_eq_zero_of_a2_zero
    (W : WeierstrassCurve ℚ) (ha₂ : W.a₂ = 0) (ha₄ : W.a₄ = 0) (ha₃ : W.a₃ ≠ 0)
    (h00 : W.toAffine.Nonsingular 0 0) :
    WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 = 0 := by
  have hvert : (0 : ℚ) ≠ W.toAffine.negY 0 0 := by
    simp only [WeierstrassCurve.Affine.negY]
    intro h
    apply ha₃
    linarith
  have hslope : W.toAffine.slope 0 0 0 0 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hvert]
    simp only [WeierstrassCurve.Affine.negY, ha₂, ha₄]
    ring_nf
  have hdouble :
      WeierstrassCurve.Affine.Point.some 0 0 h00 +
          WeierstrassCurve.Affine.Point.some 0 0 h00 =
        -WeierstrassCurve.Affine.Point.some 0 0 h00 := by
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne' hvert]
    congr 1
    refine pt_some_eq_some W ?_ ?_
    · simp only [WeierstrassCurve.Affine.addX, hslope, ha₂]
      ring
    · simp only [WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, hslope, ha₂]
      ring
  rw [hdouble, neg_add_cancel]

private lemma exists_tateCurve
    (W : WeierstrassCurve ℚ) (Q : W.toAffine.Point)
    (hQ2 : Q + Q ≠ 0) (hQ3 : Q + Q + Q ≠ 0) :
    ∃ (b c : ℚ) (_ : b ≠ 0) (C : WeierstrassCurve.VariableChange ℚ)
      (hcurve : C • W = tateCurve b c)
      (h00 : (tateCurve b c).toAffine.Nonsingular 0 0),
      vcEquiv W C (vcEquivOfEq hcurve.symm (WeierstrassCurve.Affine.Point.some 0 0 h00)) = Q := by
  obtain ⟨X, Y, hns, hQxy⟩ :
      ∃ (X Y : ℚ) (h : W.toAffine.Nonsingular X Y),
        Q = WeierstrassCurve.Affine.Point.some X Y h := by
    rcases hcase : Q with _ | ⟨X, Y, h⟩
    · exfalso
      apply hQ2
      rw [hcase]
      rfl
    · exact ⟨X, Y, h, rfl⟩
  have hnotvert : Y ≠ W.toAffine.negY X Y := fun h ↦
    hQ2 (by
      rw [hQxy]
      exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq h)
  have hden : W.a₃ + X * W.a₁ + 2 * Y ≠ 0 := by
    intro h
    apply hnotvert
    rw [WeierstrassCurve.Affine.negY]
    linarith
  set s : ℚ := (W.a₄ + 2 * X * W.a₂ - Y * W.a₁ + 3 * X ^ 2) / (W.a₃ + X * W.a₁ + 2 * Y) with hs
  set C₁ : WeierstrassCurve.VariableChange ℚ := ⟨1, X, s, Y⟩ with hC₁
  have hC₁a₃ : (C₁ • W).a₃ = W.a₃ + X * W.a₁ + 2 * Y := by
    rw [WeierstrassCurve.variableChange_a₃, hC₁]
    simp
  have hC₁a₄ : (C₁ • W).a₄ = 0 := by
    rw [WeierstrassCurve.variableChange_a₄, hC₁]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    rw [hs]
    field_simp
    ring
  have hC₁a₆ : (C₁ • W).a₆ = 0 := by
    have heq := hns.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    rw [WeierstrassCurve.variableChange_a₆, hC₁]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    linear_combination -heq
  have h00₁ : (C₁ • W).toAffine.Nonsingular 0 0 :=
    WeierstrassCurve.Affine.nonsingular_zero.mpr ⟨hC₁a₆, Or.inl (by rw [hC₁a₃]; exact hden)⟩
  have hmap₁ : vcEquiv W C₁ (WeierstrassCurve.Affine.Point.some 0 0 h00₁) = Q := by
    rw [hQxy]
    exact pt_some_eq_some W (by simp [hC₁]) (by simp [hC₁])
  have hC₁a₂ : (C₁ • W).a₂ ≠ 0 := by
    intro hzero
    apply hQ3
    have htriple := three_origin_eq_zero_of_a2_zero (C₁ • W) hzero hC₁a₄
      (by rw [hC₁a₃]; exact hden) h00₁
    have himage := congrArg (vcEquiv W C₁) htriple
    rwa [map_add, map_add, map_zero, hmap₁] at himage
  set scale : ℚˣ := Units.mk0 ((C₁ • W).a₃ / (C₁ • W).a₂)
    (div_ne_zero (by rw [hC₁a₃]; exact hden) hC₁a₂) with hscale_def
  set C : WeierstrassCurve.VariableChange ℚ := ⟨scale, X, s, Y⟩ with hC
  have hscale_val : (scale : ℚ) = (C₁ • W).a₃ / (C₁ • W).a₂ := rfl
  have hCa₂_val : (C • W).a₂ = (scale : ℚ)⁻¹ ^ 2 * (C₁ • W).a₂ := by
    rw [WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₂, hC, hC₁]
    simp
  have hCa₃_val : (C • W).a₃ = (scale : ℚ)⁻¹ ^ 3 * (C₁ • W).a₃ := by
    rw [WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₃, hC, hC₁]
    simp
  have hCa₄ : (C • W).a₄ = 0 := by
    have h1 : (C • W).a₄ = (scale : ℚ)⁻¹ ^ 4 * (C₁ • W).a₄ := by
      rw [WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₄, hC, hC₁]
      simp
    rw [h1, hC₁a₄, mul_zero]
  have hCa₆ : (C • W).a₆ = 0 := by
    have h1 : (C • W).a₆ = (scale : ℚ)⁻¹ ^ 6 * (C₁ • W).a₆ := by
      rw [WeierstrassCurve.variableChange_a₆, WeierstrassCurve.variableChange_a₆, hC, hC₁]
      simp
    rw [h1, hC₁a₆, mul_zero]
  have hCa₃a₂ : (C • W).a₃ = (C • W).a₂ := by
    rw [hCa₃_val, hCa₂_val, hscale_val]
    have h3ne : (C₁ • W).a₃ ≠ 0 := by rw [hC₁a₃]; exact hden
    field_simp [h3ne, hC₁a₂]
  have hCa₂ne : (C • W).a₂ ≠ 0 := by
    rw [hCa₂_val]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero scale.ne_zero)) hC₁a₂
  set b : ℚ := -(C • W).a₂ with hb_def
  set c : ℚ := 1 - (C • W).a₁ with hc_def
  have hb0 : b ≠ 0 := neg_ne_zero.mpr hCa₂ne
  have hcurve : C • W = tateCurve b c := by
    ext <;> simp [tateCurve, hb_def, hc_def, hCa₄, hCa₆, hCa₃a₂]
  have h00C : (C • W).toAffine.Nonsingular 0 0 :=
    WeierstrassCurve.Affine.nonsingular_zero.mpr ⟨hCa₆, Or.inl (by rw [hCa₃a₂]; exact hCa₂ne)⟩
  refine ⟨b, c, hb0, C, hcurve, hcurve ▸ h00C, ?_⟩
  rw [vcEquivOfEq_some]
  dsimp only [vcEquiv, vcMapFun]
  rw [hQxy]
  exact pt_some_eq_some W (by simp [hC]) (by simp [hC])

private lemma tate_two_nsmul (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₂ : (tateCurve b c).toAffine.Nonsingular b (b * c),
      (2 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some b (b * c) h₂ := by
  have hnotvert : (0 : ℚ) ≠ (tateCurve b c).toAffine.negY 0 0 := by
    simp only [WeierstrassCurve.Affine.negY, tateCurve]
    intro h
    apply hb
    linarith
  have hslope : (tateCurve b c).toAffine.slope 0 0 0 0 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hnotvert]
    simp [tateCurve]
  have hx : (tateCurve b c).toAffine.addX 0 0 ((tateCurve b c).toAffine.slope 0 0 0 0) = b := by
    rw [hslope]
    simp [tateCurve]
  have hy : (tateCurve b c).toAffine.addY 0 0 0 ((tateCurve b c).toAffine.slope 0 0 0 0) = b * c := by
    rw [hslope]
    simp [tateCurve, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY]
    ring
  have h₂ : (tateCurve b c).toAffine.Nonsingular b (b * c) := by
    have h := WeierstrassCurve.Affine.nonsingular_add h00 h00 (fun hxy ↦ hnotvert hxy.2)
    rwa [hx, hy] at h
  refine ⟨h₂, ?_⟩
  rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hnotvert]
  exact pt_some_eq_some (tateCurve b c) hx hy

private lemma tate_three_nsmul (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₃ : (tateCurve b c).toAffine.Nonsingular c (b - c),
      (3 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some c (b - c) h₃ := by
  obtain ⟨h₂, htwo⟩ := tate_two_nsmul b c hb h00
  have hslope : (tateCurve b c).toAffine.slope b 0 (b * c) 0 = c := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hb]
    field_simp
    ring
  have hx : (tateCurve b c).toAffine.addX b 0 ((tateCurve b c).toAffine.slope b 0 (b * c) 0) = c := by
    rw [hslope]
    simp [tateCurve]
    ring
  have hy : (tateCurve b c).toAffine.addY b 0 (b * c)
      ((tateCurve b c).toAffine.slope b 0 (b * c) 0) = b - c := by
    rw [hslope]
    simp [tateCurve, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY]
    ring
  have h₃ : (tateCurve b c).toAffine.Nonsingular c (b - c) := by
    have h := WeierstrassCurve.Affine.nonsingular_add h₂ h00 (fun hxy ↦ hb hxy.1)
    rwa [hx, hy] at h
  refine ⟨h₃, ?_⟩
  rw [show (3 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
      (2 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 by abel,
    htwo, WeierstrassCurve.Affine.Point.add_of_X_ne hb]
  exact pt_some_eq_some (tateCurve b c) hx hy

private lemma tate_four_nsmul (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0)
    (h00 : (tateCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₄ : (tateCurve b c).toAffine.Nonsingular
        (b * (b - c) / c ^ 2) (b ^ 2 * (c ^ 2 + c - b) / c ^ 3),
      (4 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some
          (b * (b - c) / c ^ 2) (b ^ 2 * (c ^ 2 + c - b) / c ^ 3) h₄ := by
  obtain ⟨h₃, hthree⟩ := tate_three_nsmul b c hb h00
  have hslope : (tateCurve b c).toAffine.slope c 0 (b - c) 0 = (b - c) / c := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hc]
    ring
  have hx : (tateCurve b c).toAffine.addX c 0 ((tateCurve b c).toAffine.slope c 0 (b - c) 0) =
      b * (b - c) / c ^ 2 := by
    rw [hslope]
    simp [tateCurve]
    field_simp [hc]
    ring
  have hy : (tateCurve b c).toAffine.addY c 0 (b - c)
      ((tateCurve b c).toAffine.slope c 0 (b - c) 0) =
      b ^ 2 * (c ^ 2 + c - b) / c ^ 3 := by
    rw [hslope]
    simp [tateCurve, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY]
    field_simp [hc]
    ring
  have h₄ : (tateCurve b c).toAffine.Nonsingular
      (b * (b - c) / c ^ 2) (b ^ 2 * (c ^ 2 + c - b) / c ^ 3) := by
    have h := WeierstrassCurve.Affine.nonsingular_add h₃ h00 (fun hxy ↦ hc hxy.1)
    rwa [hx, hy] at h
  refine ⟨h₄, ?_⟩
  rw [show (4 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
      (3 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 by abel,
    hthree, WeierstrassCurve.Affine.Point.add_of_X_ne hc]
  exact pt_some_eq_some (tateCurve b c) hx hy

private lemma tate_five_nsmul (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (h00 : (tateCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₅ : (tateCurve b c).toAffine.Nonsingular
        (b * c * (c ^ 2 + c - b) / (b - c) ^ 2)
        (b * c ^ 2 * (b ^ 2 - b * c - c ^ 3) / (b - c) ^ 3),
      (5 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some
          (b * c * (c ^ 2 + c - b) / (b - c) ^ 2)
          (b * c ^ 2 * (b ^ 2 - b * c - c ^ 3) / (b - c) ^ 3) h₅ := by
  obtain ⟨h₄, hfour⟩ := tate_four_nsmul b c hb hc h00
  have hx₄ : b * (b - c) / c ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hb (sub_ne_zero.mpr hbc)) (pow_ne_zero 2 hc)
  have hslope : (tateCurve b c).toAffine.slope
      (b * (b - c) / c ^ 2) 0 (b ^ 2 * (c ^ 2 + c - b) / c ^ 3) 0 =
      b * (c ^ 2 + c - b) / (c * (b - c)) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx₄]
    field_simp [hb, hc, sub_ne_zero.mpr hbc]
    ring
  have hx : (tateCurve b c).toAffine.addX (b * (b - c) / c ^ 2) 0
      ((tateCurve b c).toAffine.slope (b * (b - c) / c ^ 2) 0
        (b ^ 2 * (c ^ 2 + c - b) / c ^ 3) 0) =
      b * c * (c ^ 2 + c - b) / (b - c) ^ 2 := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addX, tateCurve]
    field_simp [hc, sub_ne_zero.mpr hbc]
    ring
  have hy : (tateCurve b c).toAffine.addY (b * (b - c) / c ^ 2) 0
      (b ^ 2 * (c ^ 2 + c - b) / c ^ 3)
      ((tateCurve b c).toAffine.slope (b * (b - c) / c ^ 2) 0
        (b ^ 2 * (c ^ 2 + c - b) / c ^ 3) 0) =
      b * c ^ 2 * (b ^ 2 - b * c - c ^ 3) / (b - c) ^ 3 := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, tateCurve]
    field_simp [hc, sub_ne_zero.mpr hbc]
    ring
  have h₅ : (tateCurve b c).toAffine.Nonsingular
      (b * c * (c ^ 2 + c - b) / (b - c) ^ 2)
      (b * c ^ 2 * (b ^ 2 - b * c - c ^ 3) / (b - c) ^ 3) := by
    have h := WeierstrassCurve.Affine.nonsingular_add h₄ h00 (fun hxy ↦ hx₄ hxy.1)
    rwa [hx, hy] at h
  refine ⟨h₅, ?_⟩
  rw [show (5 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
      (4 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 by abel,
    hfour, WeierstrassCurve.Affine.Point.add_of_X_ne hx₄]
  exact pt_some_eq_some (tateCurve b c) hx hy

private lemma orderNine_params (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateCurve b c).toAffine.Nonsingular 0 0)
    (horder : addOrderOf (WeierstrassCurve.Affine.Point.some 0 0 h00 :
      (tateCurve b c).toAffine.Point) = 9) :
    ∃ f : ℚ, f ≠ 0 ∧ f ≠ 1 ∧ c = f ^ 2 * (f - 1) ∧ b = f ^ 2 * (f - 1) * (f ^ 2 - f + 1) := by
  let P : (tateCurve b c).toAffine.Point := WeierstrassCurve.Affine.Point.some 0 0 h00
  have hc : c ≠ 0 := by
    intro hc0
    subst hc0
    obtain ⟨h₃, hthree⟩ := tate_three_nsmul b 0 hb h00
    have hneg : WeierstrassCurve.Affine.Point.some 0 (b - 0) h₃ = -P := by
      rw [WeierstrassCurve.Affine.Point.neg_some]
      exact pt_some_eq_some (tateCurve b 0) rfl
        (by simp [tateCurve, WeierstrassCurve.Affine.negY])
    have h4 : (4 : ℕ) • P = 0 := by
      rw [show (4 : ℕ) • P = (3 : ℕ) • P + P by abel, hthree, hneg, neg_add_cancel]
    have hdvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h4
    rw [horder] at hdvd
    norm_num at hdvd
  have hbc : b ≠ c := by
    intro hbc0
    subst hbc0
    obtain ⟨h₂, htwo⟩ := tate_two_nsmul b b hb h00
    obtain ⟨h₃, hthree⟩ := tate_three_nsmul b b hb h00
    have hneg : WeierstrassCurve.Affine.Point.some b (b * b) h₂ =
        -WeierstrassCurve.Affine.Point.some b (b - b) h₃ := by
      rw [WeierstrassCurve.Affine.Point.neg_some]
      exact pt_some_eq_some (tateCurve b b) rfl
        (by simp [tateCurve, WeierstrassCurve.Affine.negY]; ring)
    have h5 : (5 : ℕ) • P = 0 := by
      rw [show (5 : ℕ) • P = (2 : ℕ) • P + (3 : ℕ) • P by abel, htwo, hthree, hneg, neg_add_cancel]
    have hdvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h5
    rw [horder] at hdvd
    norm_num at hdvd
  obtain ⟨h₄, hfour⟩ := tate_four_nsmul b c hb hc h00
  obtain ⟨h₅, hfive⟩ := tate_five_nsmul b c hb hc hbc h00
  have hsum : (5 : ℕ) • P = -((4 : ℕ) • P) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← add_nsmul]
    norm_num
    rw [← horder]
    exact addOrderOf_nsmul_eq_zero P
  rw [hfive, hfour, WeierstrassCurve.Affine.Point.neg_some] at hsum
  have hx := ((WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hsum).1
  field_simp [hc, sub_ne_zero.mpr hbc] at hx
  have hnine : c ^ 5 - (b - c) * c ^ 3 - (b - c) ^ 3 = 0 := by
    linear_combination hx
  set f : ℚ := c ^ 2 / (b - c) with hf_def
  have hf0 : f ≠ 0 := div_ne_zero (pow_ne_zero 2 hc) (sub_ne_zero.mpr hbc)
  have hc_eq : c = f ^ 2 * (f - 1) := by
    rw [hf_def]
    field_simp [sub_ne_zero.mpr hbc]
    linear_combination -hnine
  have hb_eq : b = f ^ 2 * (f - 1) * (f ^ 2 - f + 1) := by
    have hb_c : b = c * (f ^ 2 - f + 1) := by
      rw [hf_def]
      field_simp [sub_ne_zero.mpr hbc]
      linear_combination -hnine
    rw [hb_c, hc_eq]
  have hf1 : f ≠ 1 := by
    intro hf1
    rw [hf1] at hc_eq
    norm_num at hc_eq
    exact hc hc_eq
  exact ⟨f, hf0, hf1, hc_eq, hb_eq⟩

private def psi3 (W : WeierstrassCurve ℚ) (X : ℚ) : ℚ :=
  3 * X ^ 4 + W.b₂ * X ^ 3 + 3 * W.b₄ * X ^ 2 + 3 * W.b₆ * X + W.b₈

private lemma psi3_variableChange (W : WeierstrassCurve ℚ)
    (C : WeierstrassCurve.VariableChange ℚ) (X : ℚ) :
    psi3 (C • W) ((X - C.r) / (C.u : ℚ) ^ 2) * (C.u : ℚ) ^ 8 = psi3 W X := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  simp only [psi3, WeierstrassCurve.variableChange_b₂, WeierstrassCurve.variableChange_b₄,
    WeierstrassCurve.variableChange_b₆, WeierstrassCurve.variableChange_b₈,
    Units.val_inv_eq_inv_val]
  field_simp [hu]
  ring

private lemma psi3_curve3Prime (a B : ℚ) :
    psi3 (curve3Prime a B) (-a ^ 2 / 3) = 0 := by
  simp only [psi3, curve3Prime, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private def gPoly (f X : ℚ) : ℚ :=
  f ^ 12 - 5 * f ^ 11 + 13 * f ^ 10 + f ^ 9 * X - 22 * f ^ 9 - 4 * f ^ 8 * X + 26 * f ^ 8 +
    6 * f ^ 7 * X + f ^ 6 * X ^ 2 - 22 * f ^ 7 - 4 * f ^ 6 * X - 6 * f ^ 5 * X ^ 2 + 13 * f ^ 6 -
    2 * f ^ 5 * X + 9 * f ^ 4 * X ^ 2 - 5 * f ^ 5 + 6 * f ^ 4 * X - 7 * f ^ 3 * X ^ 2 + f ^ 4 -
    5 * f ^ 3 * X + 3 * f ^ 2 * X ^ 2 + 2 * f ^ 2 * X + 3 * X ^ 3 + X ^ 2

private lemma psi3_tate_factor (f X : ℚ) :
    psi3 (tateCurve (f ^ 2 * (f - 1) * (f ^ 2 - f + 1)) (f ^ 2 * (f - 1))) X =
      (X - f ^ 3 + f ^ 2) * gPoly f X := by
  simp only [psi3, tateCurve, gPoly, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma fermat_cubic_trivial (u v : ℚ) (h : u ^ 3 + v ^ 3 = 1) :
    (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) := by
  have hflt : FermatLastTheoremWith ℚ 3 :=
    ((fermatLastTheoremWith_nat_int_rat_tfae 3).out 1 3).mp fermatLastTheoremThree
  by_cases hu : u = 0
  · subst hu
    right
    refine ⟨rfl, ?_⟩
    have hv : (v - 1) * (v ^ 2 + v + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hv with h1 | h2
    · linarith
    · exfalso
      nlinarith [sq_nonneg (2 * v + 1)]
  by_cases hv : v = 0
  · subst hv
    left
    refine ⟨?_, rfl⟩
    have hu3 : (u - 1) * (u ^ 2 + u + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hu3 with h1 | h2
    · linarith
    · exfalso
      nlinarith [sq_nonneg (2 * u + 1)]
  · exfalso
    exact hflt u v 1 hu hv one_ne_zero (by rw [h]; norm_num)

private lemma no_rat_root_cubic (x : ℚ) (h : x ^ 3 - 3 * x ^ 2 + 1 = 0) : False := by
  set p : ℤ := x.num with hp_def
  set q : ℤ := (x.den : ℤ) with hq_def
  have hq_pos : (0 : ℤ) < q := Int.natCast_pos.mpr x.pos
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hx_eq : x = (p : ℚ) / (q : ℚ) := (Rat.num_div_den x).symm
  rw [hx_eq] at h
  field_simp [hq0] at h
  have hint0 : p ^ 2 * (p - q * 3) + q ^ 3 = q ^ 3 * 0 := by exact_mod_cast h
  have hint : p ^ 3 - 3 * p ^ 2 * q + q ^ 3 = 0 := by linear_combination hint0
  have hp_dvd : p ∣ q ^ 3 := ⟨3 * p * q - p ^ 2, by linear_combination hint⟩
  have hq_dvd : q ∣ p ^ 3 := ⟨3 * p ^ 2 - q ^ 2, by linear_combination hint⟩
  have hp_nat : p.natAbs ∣ x.den ^ 3 := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hp_dvd
    simpa [hq_def, Int.natAbs_pow] using h1
  have hq_nat : x.den ∣ p.natAbs ^ 3 := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hq_dvd
    simpa [hq_def, Int.natAbs_pow] using h1
  have hcop : Nat.Coprime p.natAbs x.den := x.reduced
  have hp1 : p.natAbs = 1 := by
    have h1 : p.natAbs ∣ Nat.gcd p.natAbs (x.den ^ 3) := Nat.dvd_gcd dvd_rfl hp_nat
    rw [(hcop.pow_right 3).gcd_eq_one] at h1
    exact Nat.dvd_one.mp h1
  have hq1 : x.den = 1 := by
    have h1 : x.den ∣ Nat.gcd x.den (p.natAbs ^ 3) := Nat.dvd_gcd dvd_rfl hq_nat
    rw [(hcop.symm.pow_right 3).gcd_eq_one] at h1
    exact Nat.dvd_one.mp h1
  have hq_eq : q = 1 := by simp [hq_def, hq1]
  rcases Int.natAbs_eq_iff.mp hp1 with hp_pos | hp_neg
  · rw [hp_pos, hq_eq] at hint
    norm_num at hint
  · rw [hp_neg, hq_eq] at hint
    norm_num at hint

private lemma no_nonzero_rat_y2_y_x3 (x y : ℚ) (hx : x ≠ 0) (heq : y ^ 2 + y = x ^ 3) : False := by
  have hx3 : x ^ 3 + 1 ≠ 0 := by
    intro h0
    nlinarith [sq_nonneg (2 * y + 1)]
  set xp : ℚ := (x ^ 3 + 1) / x ^ 2 with hxp_def
  set yp : ℚ := (x ^ 3 * y - 2 * y - 1) / x ^ 3 with hyp_def
  have hE' : yp ^ 2 + yp = xp ^ 3 - 7 := by
    rw [hxp_def, hyp_def]
    field_simp [hx]
    linear_combination (x ^ 6 - 4 * x ^ 3 + 4) * heq
  set X : ℚ := 4 * xp with hX_def
  set Y : ℚ := 8 * yp + 4 with hY_def
  have hW : Y ^ 2 = X ^ 3 - 432 := by
    rw [hX_def, hY_def]
    linear_combination 64 * hE'
  have hxp0 : xp ≠ 0 := div_ne_zero hx3 (pow_ne_zero 2 hx)
  have hX0 : X ≠ 0 := mul_ne_zero (by norm_num) hxp0
  have h6X : 6 * X ≠ 0 := mul_ne_zero (by norm_num) hX0
  set u : ℚ := (36 + Y) / (6 * X) with hu_def
  set v : ℚ := (36 - Y) / (6 * X) with hv_def
  have huv : u ^ 3 + v ^ 3 = 1 := by
    rw [hu_def, hv_def]
    field_simp [h6X]
    linear_combination 216 * hW
  have huv_sum : u + v = 1 := by
    rcases fermat_cubic_trivial u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hX12 : X = 12 := by
    rw [hu_def, hv_def] at huv_sum
    field_simp [h6X] at huv_sum
    linarith
  have hxp3 : xp = 3 := by
    rw [hX_def] at hX12
    linarith
  have hcubic : x ^ 3 - 3 * x ^ 2 + 1 = 0 := by
    rw [hxp_def] at hxp3
    field_simp [hx] at hxp3
    linear_combination hxp3
  exact no_rat_root_cubic x hcubic

private lemma gPoly_no_solution (f X₀ : ℚ) (hf0 : f ≠ 0) (hf1 : f ≠ 1)
    (hg : gPoly f X₀ = 0) : False := by
  have hf2 : f ^ 2 - f + 1 ≠ 0 := by
    intro h
    nlinarith [sq_nonneg (2 * f - 1)]
  have hX0 : X₀ ≠ 0 := by
    intro h0
    subst h0
    have hval : gPoly f 0 = (f - 1) ^ 2 * f ^ 4 * (f ^ 2 - f + 1) ^ 3 := by
      simp only [gPoly]
      ring
    rw [hval] at hg
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hf1))
      (pow_ne_zero 4 hf0)) (pow_ne_zero 3 hf2) hg
  set D : ℚ := X₀ - f ^ 4 + 2 * f ^ 3 - 2 * f ^ 2 + f with hD_def
  have hD : D ≠ 0 := by
    intro h0
    have hX : X₀ = f ^ 4 - 2 * f ^ 3 + 2 * f ^ 2 - f := by linarith
    have hval : gPoly f (f ^ 4 - 2 * f ^ 3 + 2 * f ^ 2 - f) =
        f ^ 2 * (f - 1) ^ 6 * (f ^ 2 - f + 1) ^ 3 := by
      simp only [gPoly]
      ring
    rw [hX, hval] at hg
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hf0)
      (pow_ne_zero 6 (sub_ne_zero.mpr hf1))) (pow_ne_zero 3 hf2) hg
  set N : ℚ := X₀ - f ^ 5 + 2 * f ^ 4 - 2 * f ^ 3 + f ^ 2 with hN_def
  have hN : N ≠ 0 := by
    intro h0
    have hX : X₀ = f ^ 5 - 2 * f ^ 4 + 2 * f ^ 3 - f ^ 2 := by linarith
    have hval : gPoly f (f ^ 5 - 2 * f ^ 4 + 2 * f ^ 3 - f ^ 2) =
        (f - 1) ^ 4 * f ^ 6 * (f ^ 2 - f + 1) ^ 3 := by
      simp only [gPoly]
      ring
    rw [hX, hval] at hg
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (sub_ne_zero.mpr hf1))
      (pow_ne_zero 6 hf0)) (pow_ne_zero 3 hf2) hg
  set ynum : ℚ :=
    -f ^ 14 + 6 * f ^ 13 - 18 * f ^ 12 + f ^ 11 * X₀ + 35 * f ^ 11 - 3 * f ^ 10 * X₀ -
      48 * f ^ 10 + 6 * f ^ 9 * X₀ + f ^ 8 * X₀ ^ 2 + 48 * f ^ 9 - 10 * f ^ 8 * X₀ -
      7 * f ^ 7 * X₀ ^ 2 - 35 * f ^ 8 + 14 * f ^ 7 * X₀ + 15 * f ^ 6 * X₀ ^ 2 + 18 * f ^ 7 -
      16 * f ^ 6 * X₀ - 20 * f ^ 5 * X₀ ^ 2 - 6 * f ^ 6 + 13 * f ^ 5 * X₀ + 16 * f ^ 4 * X₀ ^ 2 +
      f ^ 5 - 7 * f ^ 4 * X₀ - 7 * f ^ 3 * X₀ ^ 2 + 3 * f ^ 2 * X₀ ^ 3 + 2 * f ^ 3 * X₀ +
      f ^ 2 * X₀ ^ 2 - 3 * f * X₀ ^ 3 + f * X₀ ^ 2 + 2 * X₀ ^ 3 with hynum_def
  set yden : ℚ := -2 * X₀ * f ^ 3 * D ^ 2 with hyden_def
  set qfac : ℚ :=
    -(f - 1) * f ^ 2 *
      (-f ^ 13 + 6 * f ^ 12 - 18 * f ^ 11 + f ^ 10 * X₀ + 35 * f ^ 10 - 3 * f ^ 9 * X₀ -
        48 * f ^ 9 + 6 * f ^ 8 * X₀ - f ^ 7 * X₀ ^ 2 + 48 * f ^ 8 - 10 * f ^ 7 * X₀ +
        3 * f ^ 6 * X₀ ^ 2 - 35 * f ^ 7 + 14 * f ^ 6 * X₀ - 7 * f ^ 5 * X₀ ^ 2 + 18 * f ^ 6 -
        16 * f ^ 5 * X₀ + 8 * f ^ 4 * X₀ ^ 2 - 6 * f ^ 5 + 13 * f ^ 4 * X₀ - 6 * f ^ 3 * X₀ ^ 2 +
        2 * f ^ 2 * X₀ ^ 3 + f ^ 4 - 7 * f ^ 3 * X₀ + 3 * f ^ 2 * X₀ ^ 2 - 3 * f * X₀ ^ 3 +
        2 * f ^ 2 * X₀ - f * X₀ ^ 2 + 3 * X₀ ^ 3 + X₀ ^ 2) with hqfac_def
  have hid : ynum * (ynum + yden) + 4 * X₀ ^ 2 * D * (f - 1) ^ 3 * N ^ 3 = qfac * gPoly f X₀ := by
    simp only [hynum_def, hyden_def, hD_def, hN_def, hqfac_def, gPoly]
    ring
  rw [hg, mul_zero] at hid
  set U : ℚ := (f - 1) * N / (f ^ 2 * D) with hU_def
  set y : ℚ := ynum / yden with hy_def
  have hU : U ≠ 0 :=
    div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hf1) hN) (mul_ne_zero (pow_ne_zero 2 hf0) hD)
  have hy_eq : y ^ 2 + y = (-U) ^ 3 := by
    rw [hy_def, hU_def, hyden_def]
    field_simp [hX0, hf0, hD]
    rw [hyden_def] at hid
    linear_combination hid
  exact no_nonzero_rat_y2_y_x3 (-U) y (neg_ne_zero.mpr hU) hy_eq

theorem no_rational_point_of_order_twentySeven
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) :
    addOrderOf P ≠ 27 := by
  intro hP
  let T : E.toAffine.Point := (9 : ℕ) • P
  have hT0 : T ≠ 0 := by
    intro h0
    have hdvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
    rw [hP] at hdvd
    norm_num at hdvd
  have hT3 : T + T + T = 0 := by
    have h27 : T + T + T = (27 : ℕ) • P := by
      dsimp only [T]
      abel
    rw [h27, ← hP]
    exact addOrderOf_nsmul_eq_zero P
  obtain ⟨a, B, hB, haB, h00, e₁, he₁T⟩ := exists_curve3 E T hT0 hT3
  let P₁ : (curve3 a B).toAffine.Point := e₁ P
  have hP₁ : addOrderOf P₁ = 27 := by
    dsimp only [P₁]
    rw [AddEquiv.addOrderOf_eq, hP]
  have h9P₁ : (9 : ℕ) • P₁ = WeierstrassCurve.Affine.Point.some 0 0 h00 := by
    dsimp only [P₁]
    rw [← map_nsmul]
    exact he₁T
  have hΔ' : (curve3Prime a B).Δ ≠ 0 := by
    rw [curve3Prime_Δ]
    exact mul_ne_zero hB (pow_ne_zero 3 haB)
  let φ := phiHom a B hB hΔ' h00
  let Q : (curve3Prime a B).toAffine.Point := φ P₁
  let R : (curve3 a B).toAffine.Point := (3 : ℕ) • P₁
  have hR0 : R ≠ 0 := by
    intro h0
    have hdvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
    rw [hP₁] at hdvd
    norm_num at hdvd
  have h2R0 : R + R ≠ 0 := by
    intro h0
    have h6 : (6 : ℕ) • P₁ = 0 := by
      rw [show (6 : ℕ) • P₁ = R + R by dsimp only [R]; abel]
      exact h0
    have hdvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h6
    rw [hP₁] at hdvd
    norm_num at hdvd
  have h3R0 : (3 : ℕ) • R ≠ 0 := by
    intro h0
    have h9 : (9 : ℕ) • P₁ = 0 := by
      rw [show (9 : ℕ) • P₁ = (3 : ℕ) • R by dsimp only [R]; abel]
      exact h0
    have hdvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h9
    rw [hP₁] at hdvd
    norm_num at hdvd
  obtain ⟨x₃, y₃, hRns, hRxy⟩ :
      ∃ (x₃ y₃ : ℚ) (h : (curve3 a B).toAffine.Nonsingular x₃ y₃),
        R = WeierstrassCurve.Affine.Point.some x₃ y₃ h := by
    rcases hcase : R with _ | ⟨x₃, y₃, h⟩
    · exact absurd (by rw [hcase]; rfl) hR0
    · exact ⟨x₃, y₃, h, rfl⟩
  have hx₃ : x₃ ≠ 0 := by
    intro hx0
    subst hx0
    apply h3R0
    have hTT := curve3_three_T a B hB h00
    have hT3' : (3 : ℕ) • (WeierstrassCurve.Affine.Point.some 0 0 h00 :
        (curve3 a B).toAffine.Point) = 0 := by
      rw [show (3 : ℕ) • (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (curve3 a B).toAffine.Point) =
        WeierstrassCurve.Affine.Point.some 0 0 h00 +
          WeierstrassCurve.Affine.Point.some 0 0 h00 +
          WeierstrassCurve.Affine.Point.some 0 0 h00 by abel, hTT, neg_add_cancel]
    rcases curve3_x_eq_zero a B y₃ hRns h00 with hR' | hR'
    · rw [hRxy, hR', hT3']
    · rw [hRxy, hR',
        show (3 : ℕ) • (-WeierstrassCurve.Affine.Point.some 0 0 h00 :
            (curve3 a B).toAffine.Point) =
          -((3 : ℕ) • (WeierstrassCurve.Affine.Point.some 0 0 h00 :
            (curve3 a B).toAffine.Point)) by abel,
        hT3', neg_zero]
  have h3Q_eq : (3 : ℕ) • Q =
      WeierstrassCurve.Affine.Point.some (phiX a B x₃) (phiY a B x₃ y₃)
        (phi_nonsingular a B x₃ y₃ hΔ' hx₃ hRns.1) := by
    have h1 : (3 : ℕ) • Q = φ R := by
      dsimp only [Q, R]
      rw [← map_nsmul]
    rw [h1, hRxy]
    dsimp only [φ]
    rw [phiHom_apply]
    dsimp only [phiFun]
    rw [dite_eq_right hx₃]
  have h3Q_ne : (3 : ℕ) • Q ≠ 0 := by
    rw [h3Q_eq]
    exact WeierstrassCurve.Affine.Point.some_ne_zero _
  have h9Q : (9 : ℕ) • Q = 0 := by
    dsimp only [Q]
    rw [← map_nsmul, h9P₁]
    dsimp only [φ]
    rw [phiHom_apply]
    simp [phiFun]
  have hQ_ord : addOrderOf Q = 9 := by
    have hdvd9 : addOrderOf Q ∣ 9 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h9Q
    have hndvd3 : ¬(addOrderOf Q ∣ 3) := fun hd ↦
      h3Q_ne (addOrderOf_dvd_iff_nsmul_eq_zero.mp hd)
    have hpos : 0 < addOrderOf Q := Nat.pos_of_ne_zero (fun h0 ↦ by
      rw [h0] at hdvd9
      norm_num at hdvd9)
    have hle : addOrderOf Q ≤ 9 := Nat.le_of_dvd (by norm_num) hdvd9
    interval_cases h : addOrderOf Q <;>
      first | (norm_num at hdvd9; done) | (norm_num at hndvd3; done) | rfl
  have hphiX_ne : phiX a B x₃ ≠ -a ^ 2 / 3 := by
    intro hbad
    have hdiv3 : 3 * x₃ ^ 3 + a ^ 2 * x₃ ^ 2 + 3 * a * B * x₃ + 3 * B ^ 2 = 0 := by
      simp only [phiX] at hbad
      field_simp [hx₃] at hbad
      linear_combination hbad
    have hnotvert : y₃ ≠ (curve3 a B).toAffine.negY x₃ y₃ := fun hv ↦
      h2R0 (by
        rw [hRxy]
        exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq hv)
    set dR : ℚ := 2 * y₃ + a * x₃ + B with hdR_def
    have hdR : dR ≠ 0 := by
      intro hd0
      apply hnotvert
      simp only [WeierstrassCurve.Affine.negY, curve3]
      linear_combination hd0
    have heqR := hRns.1
    rw [WeierstrassCurve.Affine.equation_iff] at heqR
    simp only [curve3] at heqR
    have hslopeR : (curve3 a B).toAffine.slope x₃ x₃ y₃ y₃ =
        (3 * x₃ ^ 2 - a * y₃) / dR := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hnotvert]
      simp only [WeierstrassCurve.Affine.negY, curve3, hdR_def]
      field_simp [hdR]
      ring
    have hx2R : (curve3 a B).toAffine.addX x₃ x₃
        ((curve3 a B).toAffine.slope x₃ x₃ y₃ y₃) = x₃ := by
      rw [hslopeR]
      simp only [WeierstrassCurve.Affine.addX, curve3]
      field_simp [hdR]
      rw [hdR_def]
      linear_combination -(a ^ 2 + 12 * x₃) * heqR - x₃ * hdiv3
    have h2R_eq : R + R =
        WeierstrassCurve.Affine.Point.some
          ((curve3 a B).toAffine.addX x₃ x₃ ((curve3 a B).toAffine.slope x₃ x₃ y₃ y₃))
          ((curve3 a B).toAffine.addY x₃ x₃ y₃ ((curve3 a B).toAffine.slope x₃ x₃ y₃ y₃))
          (WeierstrassCurve.Affine.nonsingular_add hRns hRns (fun hp ↦ hnotvert hp.2)) := by
      rw [hRxy]
      exact WeierstrassCurve.Affine.Point.add_self_of_Y_ne hnotvert
    rcases (WeierstrassCurve.Affine.Point.X_eq_iff
      (h₁ := WeierstrassCurve.Affine.nonsingular_add hRns hRns (fun hp ↦ hnotvert hp.2))
      (h₂ := hRns)).mp hx2R with hcase | hcase
    · rw [← h2R_eq, ← hRxy] at hcase
      exact hR0 (add_left_cancel (hcase.trans (add_zero R).symm))
    · rw [← h2R_eq, ← hRxy] at hcase
      apply h3R0
      rw [show (3 : ℕ) • R = R + R + R by abel, hcase, neg_add_cancel]
  have hQ2 : Q + Q ≠ 0 := by
    intro h0
    have hdvd : addOrderOf Q ∣ 2 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [two_nsmul]; exact h0)
    rw [hQ_ord] at hdvd
    norm_num at hdvd
  have hQ3 : Q + Q + Q ≠ 0 := by
    intro h0
    apply h3Q_ne
    rw [show (3 : ℕ) • Q = Q + Q + Q by abel]
    exact h0
  obtain ⟨b, c, hb, C, hcurve, h00t, heQ⟩ := exists_tateCurve (curve3Prime a B) Q hQ2 hQ3
  let e₂ : (tateCurve b c).toAffine.Point ≃+ (curve3Prime a B).toAffine.Point :=
    (vcEquivOfEq hcurve.symm).trans (vcEquiv (curve3Prime a B) C)
  have he₂0 : e₂ (WeierstrassCurve.Affine.Point.some 0 0 h00t) = Q := heQ
  have htate_ord : addOrderOf (WeierstrassCurve.Affine.Point.some 0 0 h00t :
      (tateCurve b c).toAffine.Point) = 9 := by
    rw [← he₂0, AddEquiv.addOrderOf_eq] at hQ_ord
    exact hQ_ord
  obtain ⟨f, hf0, hf1, hc_eq, hb_eq⟩ := orderNine_params b c hb h00t htate_ord
  obtain ⟨h3t, h3t_eq⟩ := tate_three_nsmul b c hb h00t
  set X₀ : ℚ := (-a ^ 2 / 3 - C.r) / (C.u : ℚ) ^ 2 with hX₀_def
  have hpsi_tate : psi3 (tateCurve b c) X₀ = 0 := by
    have h1 := psi3_variableChange (curve3Prime a B) C (-a ^ 2 / 3)
    rw [hcurve, ← hX₀_def, psi3_curve3Prime] at h1
    exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 8 C.u.ne_zero)
  have hX₀_ne_c : X₀ ≠ c := by
    intro hXc
    have hmap3 : e₂ ((3 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00t) = (3 : ℕ) • Q := by
      rw [map_nsmul, he₂0]
    rw [h3t_eq, h3Q_eq] at hmap3
    dsimp only [e₂, AddEquiv.trans_apply] at hmap3
    rw [vcEquivOfEq_some] at hmap3
    dsimp only [vcEquiv, vcMapFun] at hmap3
    have hx_eq := ((WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hmap3).1
    apply hphiX_ne
    rw [← hx_eq, ← hXc, hX₀_def]
    field_simp [C.u.ne_zero]
    ring
  rw [hb_eq, hc_eq, psi3_tate_factor] at hpsi_tate
  have hlin_ne : X₀ - f ^ 3 + f ^ 2 ≠ 0 := by
    intro h0
    apply hX₀_ne_c
    rw [hc_eq]
    linear_combination h0
  have hg : gPoly f X₀ = 0 := (mul_eq_zero.mp hpsi_tate).resolve_left hlin_ne
  exact gPoly_no_solution f X₀ hf0 hf1 hg

end MazurTorsion.Kubert
