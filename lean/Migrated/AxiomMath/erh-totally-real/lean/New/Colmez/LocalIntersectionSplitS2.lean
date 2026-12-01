import New.Colmez.LocalIntersectionSplit

/-!
# The local intersection number `n_φ` at a split place for the function of the places of `S₂`

Yuan–Zhang, *On the averaged Colmez conjecture*, §7.2 (4): at the two places `v ∈ S₂` (split in
`E`) the Schwartz function is

`φ_v = 1_{O_B^× × O_F^×} - (1 + N_v + N_v²)⁻¹ · 1_{ϖ_v⁻¹ (O_B)₂ × O_F^×}`,
`(O_B)₂ = {x ∈ O_B : v(q(x)) = 2}`.

With `B_v = M₂(K_w)`, `q = det`: the first function is `unitMatFn w` (`1_{GL₂(O_w)} ⊗ 1_{O_w^×}`),
the second is `scaledNormTwoFn w ϖ` (`ϖ x ∈ M₂(O_w)`, `det x` a unit, `u` a unit), and
`s2MatFn w ϖ κ = unitMatFn w - κ · scaledNormTwoFn w ϖ`.

* `splitIntersection_s2MatFn`: for `y = diag(a, d)`, `a, d ≠ 0`, `ϖ` a uniformizer and every `κ`,

  `n_φ(y, u) = - κ · 1_{ϖ⁻¹ (O_B)₂ × O^×}(y, u)`

  (`n_φ = splitIntersection`, the expression of Proposition 8.5 of the source);
* `splitIntersection_s2MatFn_one`: in particular `n_φ(1, u) = - κ` for a unit `u`;
* `two_mul_splitIntersection_s2MatFn_add_log`: `2 n_φ log N_w + log |u q(y)| φ = - 2 κ log N_w ·
  1_{ϖ⁻¹ (O_B)₂ × O^×}(y, u)`.

**This is not the value stated in the source.** The proof of Lemma 8.7 (2) there says: "If
`v ∈ S₂`, the computation is similar, and we will get everywhere `0`", and Lemma 8.7 (2) asserts
`n_φ(y, u) = φ(y, u) · ½ v(q(y))`, which is `0` at `S₂`. With the formula of Proposition 8.5 the
value is `- κ` at `y = 1`: the unit part contributes `0` and the second part contributes
`1_{ϖ⁻¹ (O_B)₂}(y) · ½ v(q(ϖ y)) = 1_{ϖ⁻¹ (O_B)₂}(y)`. (In Proposition 9.2 (2) only
`2 n_φ log N_v - c_φ` enters; the same shift occurs in `c_φ` at `S₂`.)
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Matrix

variable {K : Type*} [Field K] [NumberField K] (w : FinPlace K)

open scoped Classical

/-- `1_{GL₂(O_w)} ⊗ 1_{O_w^×}`. -/
def unitMatFn (x : Matrix (Fin 2) (Fin 2) (LocField w)) (u : LocField w) : ℝ :=
  if (∀ i j, x i j ∈ LocInt w) ∧ Valued.v x.det = 1 ∧ Valued.v u = 1 then 1 else 0

/-- `1_{ϖ⁻¹ (O_B)₂} ⊗ 1_{O_w^×}`: `ϖ x` integral, `det x` a unit, `u` a unit. -/
def scaledNormTwoFn (ϖ : LocField w) (x : Matrix (Fin 2) (Fin 2) (LocField w))
    (u : LocField w) : ℝ :=
  if (∀ i j, ϖ * x i j ∈ LocInt w) ∧ Valued.v x.det = 1 ∧ Valued.v u = 1 then 1 else 0

/-- The function of the places of `S₂`: `1_{O_B^× × O^×} - κ · 1_{ϖ⁻¹ (O_B)₂ × O^×}`. -/
def s2MatFn (ϖ : LocField w) (κ : ℝ) (x : Matrix (Fin 2) (Fin 2) (LocField w))
    (u : LocField w) : ℝ :=
  unitMatFn w x u - κ * scaledNormTwoFn w ϖ x u

lemma det_diagonal_mul_upper (a d b : LocField w) :
    (Matrix.diagonal ![a, d] * !![1, b; 0, 1]).det = a * d := by
  simp [Matrix.det_fin_two]

lemma det_diagonal_mul_lower (a d b : LocField w) :
    (Matrix.diagonal ![a, d] * !![1, 0; b, 1]).det = a * d := by
  simp [Matrix.det_fin_two]

/-- The unit part does not meet the classes `b ∉ O_w`. -/
lemma unitMatFn_mul_splitMultiplicity_upper (a d u b : LocField w) :
    unitMatFn w (Matrix.diagonal ![a, d] * !![1, b; 0, 1]) u * splitMultiplicity w b = 0 := by
  by_cases hb : b ∈ LocInt w
  · rw [splitMultiplicity_of_mem w hb, mul_zero]
  · have hn : ¬ ((∀ i j, (Matrix.diagonal ![a, d] * !![1, b; 0, 1] :
        Matrix (Fin 2) (Fin 2) (LocField w)) i j ∈ LocInt w) ∧
        Valued.v (Matrix.diagonal ![a, d] * !![1, b; 0, 1] :
          Matrix (Fin 2) (Fin 2) (LocField w)).det = 1 ∧ Valued.v u = 1) := by
      rintro ⟨hint, hdet, -⟩
      rw [det_diagonal_mul_upper] at hdet
      have ha : a ∈ LocInt w := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using hint 0 0
      have hd : d ∈ LocInt w := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using hint 1 1
      have hab : a * b ∈ LocInt w := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using hint 0 1
      -- `a` is a unit of `O_w`
      have hva : Valued.v a = 1 := by
        have h1 : Valued.v a * Valued.v d = 1 := by rw [← map_mul]; exact hdet
        refine le_antisymm ha ?_
        calc (1 : _) = Valued.v a * Valued.v d := h1.symm
          _ ≤ Valued.v a * 1 := mul_le_mul' le_rfl hd
          _ = Valued.v a := mul_one _
      have h2 : Valued.v (a * b) ≤ 1 := hab
      rw [map_mul, hva, one_mul] at h2
      exact hb h2
    simp only [unitMatFn, hn, ↓reduceIte, zero_mul]

lemma unitMatFn_mul_splitMultiplicity_lower (a d u b : LocField w) :
    unitMatFn w (Matrix.diagonal ![a, d] * !![1, 0; b, 1]) u * splitMultiplicity w b = 0 := by
  by_cases hb : b ∈ LocInt w
  · rw [splitMultiplicity_of_mem w hb, mul_zero]
  · have hn : ¬ ((∀ i j, (Matrix.diagonal ![a, d] * !![1, 0; b, 1] :
        Matrix (Fin 2) (Fin 2) (LocField w)) i j ∈ LocInt w) ∧
        Valued.v (Matrix.diagonal ![a, d] * !![1, 0; b, 1] :
          Matrix (Fin 2) (Fin 2) (LocField w)).det = 1 ∧ Valued.v u = 1) := by
      rintro ⟨hint, hdet, -⟩
      rw [det_diagonal_mul_lower] at hdet
      have ha : a ∈ LocInt w := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using hint 0 0
      have hd : d ∈ LocInt w := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using hint 1 1
      have hdb : d * b ∈ LocInt w := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using hint 1 0
      have hvd : Valued.v d = 1 := by
        have h1 : Valued.v a * Valued.v d = 1 := by rw [← map_mul]; exact hdet
        refine le_antisymm hd ?_
        calc (1 : _) = Valued.v a * Valued.v d := h1.symm
          _ ≤ 1 * Valued.v d := mul_le_mul' ha le_rfl
          _ = Valued.v d := one_mul _
      have h2 : Valued.v (d * b) ≤ 1 := hdb
      rw [map_mul, hvd, one_mul] at h2
      exact hb h2
    simp only [unitMatFn, hn, ↓reduceIte, zero_mul]

private lemma ite_and_three (P Q R : Prop) {dPQR : Decidable (P ∧ Q ∧ R)} {dQ : Decidable Q}
    {dPR : Decidable (P ∧ R)} :
    @ite ℝ (P ∧ Q ∧ R) dPQR 1 0 = @ite ℝ Q dQ 1 0 * @ite ℝ (P ∧ R) dPR 1 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR]

/-- The second part at `y n(b)` is the standard function at `(ϖ y) n(b)`, when `det y` is a
unit. -/
lemma scaledNormTwoFn_diagonal_mul_upper (ϖ a d u b : LocField w) :
    scaledNormTwoFn w ϖ (Matrix.diagonal ![a, d] * !![1, b; 0, 1]) u =
      (if Valued.v (a * d) = 1 then 1 else 0) *
        stdMatFn w (Matrix.diagonal ![ϖ * a, ϖ * d] * !![1, b; 0, 1]) u := by
  have hentry (i j : Fin 2) : ϖ * (Matrix.diagonal ![a, d] * !![1, b; 0, 1] :
      Matrix (Fin 2) (Fin 2) (LocField w)) i j =
      (Matrix.diagonal ![ϖ * a, ϖ * d] * !![1, b; 0, 1] :
        Matrix (Fin 2) (Fin 2) (LocField w)) i j := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]
  simp only [scaledNormTwoFn, stdMatFn, hentry, det_diagonal_mul_upper]
  exact ite_and_three _ _ _

lemma scaledNormTwoFn_diagonal_mul_lower (ϖ a d u b : LocField w) :
    scaledNormTwoFn w ϖ (Matrix.diagonal ![a, d] * !![1, 0; b, 1]) u =
      (if Valued.v (a * d) = 1 then 1 else 0) *
        stdMatFn w (Matrix.diagonal ![ϖ * a, ϖ * d] * !![1, 0; b, 1]) u := by
  have hentry (i j : Fin 2) : ϖ * (Matrix.diagonal ![a, d] * !![1, 0; b, 1] :
      Matrix (Fin 2) (Fin 2) (LocField w)) i j =
      (Matrix.diagonal ![ϖ * a, ϖ * d] * !![1, 0; b, 1] :
        Matrix (Fin 2) (Fin 2) (LocField w)) i j := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]
  simp only [scaledNormTwoFn, stdMatFn, hentry, det_diagonal_mul_lower]
  exact ite_and_three _ _ _

lemma scaledNormTwoFn_diagonal (ϖ a d u : LocField w) :
    scaledNormTwoFn w ϖ (Matrix.diagonal ![a, d]) u =
      (if Valued.v (a * d) = 1 then 1 else 0) *
        stdMatFn w (Matrix.diagonal ![ϖ * a, ϖ * d]) u := by
  have hentry (i j : Fin 2) : ϖ * (Matrix.diagonal ![a, d] :
      Matrix (Fin 2) (Fin 2) (LocField w)) i j =
      (Matrix.diagonal ![ϖ * a, ϖ * d] : Matrix (Fin 2) (Fin 2) (LocField w)) i j := by
    fin_cases i <;> fin_cases j <;> simp
  have hdet : (Matrix.diagonal ![a, d] : Matrix (Fin 2) (Fin 2) (LocField w)).det = a * d := by
    simp
  simp only [scaledNormTwoFn, stdMatFn, hentry, hdet]
  exact ite_and_three _ _ _

/-- **The local intersection number of the function of `S₂` at a split place**:
`n_φ(y, u) = - κ · 1_{ϖ⁻¹ (O_B)₂ × O^×}(y, u)` for `y = diag(a, d)` and a uniformizer `ϖ`. -/
theorem splitIntersection_s2MatFn (ϖ : LocField w) (hϖ : ‖ϖ‖ = (w.q : ℝ)⁻¹) (κ : ℝ)
    (a d u : LocField w) (ha : a ≠ 0) (hd : d ≠ 0) :
    splitIntersection w (s2MatFn w ϖ κ) (Matrix.diagonal ![a, d]) u =
      -κ * scaledNormTwoFn w ϖ (Matrix.diagonal ![a, d]) u := by
  have hq1 := one_lt_q_real K w
  have hlog : Real.log (w.q : ℝ) ≠ 0 := (Real.log_pos hq1).ne'
  have hϖ0 : ϖ ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hϖ
    exact (inv_pos.2 (q_real_pos K w)).ne hϖ
  -- reduce to the standard function at `ϖ y`
  have key : splitIntersection w (s2MatFn w ϖ κ) (Matrix.diagonal ![a, d]) u =
      -κ * ((if Valued.v (a * d) = 1 then (1 : ℝ) else 0) *
        splitIntersection w (stdMatFn w) (Matrix.diagonal ![ϖ * a, ϖ * d]) u) := by
    have e1 (b : LocField w) :
        s2MatFn w ϖ κ (Matrix.diagonal ![a, d] * !![1, b; 0, 1]) u * splitMultiplicity w b =
          -κ * ((if Valued.v (a * d) = 1 then (1 : ℝ) else 0) *
            (stdMatFn w (Matrix.diagonal ![ϖ * a, ϖ * d] * !![1, b; 0, 1]) u *
              splitMultiplicity w b)) := by
      rw [s2MatFn, sub_mul, unitMatFn_mul_splitMultiplicity_upper,
        scaledNormTwoFn_diagonal_mul_upper]
      ring
    have e2 (b : LocField w) :
        s2MatFn w ϖ κ (Matrix.diagonal ![a, d] * !![1, 0; b, 1]) u * splitMultiplicity w b =
          -κ * ((if Valued.v (a * d) = 1 then (1 : ℝ) else 0) *
            (stdMatFn w (Matrix.diagonal ![ϖ * a, ϖ * d] * !![1, 0; b, 1]) u *
              splitMultiplicity w b)) := by
      rw [s2MatFn, sub_mul, unitMatFn_mul_splitMultiplicity_lower,
        scaledNormTwoFn_diagonal_mul_lower]
      ring
    unfold splitIntersection
    rw [tsum_congr fun x : LocField w ⧸ localScaledLattice K w 1 ↦ e1 (Quotient.out x),
      tsum_congr fun x : LocField w ⧸ localScaledLattice K w 1 ↦ e2 (Quotient.out x),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left]
    ring
  have hstd := splitIntersection_std w (ϖ * a) (ϖ * d) u (mul_ne_zero hϖ0 ha)
    (mul_ne_zero hϖ0 hd)
  rw [key, scaledNormTwoFn_diagonal]
  by_cases h1 : Valued.v (a * d) = 1
  · simp only [h1, ↓reduceIte, one_mul]
    -- `|ϖ a · ϖ d| = q⁻²`
    have hn : ‖ϖ * a * (ϖ * d)‖ = (w.q : ℝ)⁻¹ * (w.q : ℝ)⁻¹ := by
      have e : ϖ * a * (ϖ * d) = ϖ * ϖ * (a * d) := by ring
      rw [e, norm_mul, norm_mul, hϖ, norm_eq_one_of_valued_eq_one (K := K) (w := w) h1, mul_one]
    have hlogn : Real.log ‖ϖ * a * (ϖ * d)‖ = -(2 * Real.log (w.q : ℝ)) := by
      rw [hn, Real.log_mul (inv_ne_zero (q_real_pos K w).ne') (inv_ne_zero (q_real_pos K w).ne'),
        Real.log_inv]
      ring
    rw [hlogn] at hstd
    have h2 : splitIntersection w (stdMatFn w) (Matrix.diagonal ![ϖ * a, ϖ * d]) u =
        stdMatFn w (Matrix.diagonal ![ϖ * a, ϖ * d]) u := by
      refine mul_right_cancel₀ hlog ?_
      rw [hstd]
      ring
    rw [h2]
  · simp only [h1, ↓reduceIte, zero_mul, mul_zero]

/-- At `y = 1` and a unit `u`: `n_φ(1, u) = - κ`. -/
theorem splitIntersection_s2MatFn_one (ϖ : LocField w) (hϖ : ‖ϖ‖ = (w.q : ℝ)⁻¹) (κ : ℝ)
    (u : LocField w) (hu : Valued.v u = 1) :
    splitIntersection w (s2MatFn w ϖ κ) (Matrix.diagonal ![1, 1]) u = -κ := by
  rw [splitIntersection_s2MatFn w ϖ hϖ κ 1 1 u one_ne_zero one_ne_zero]
  have hϖint : ϖ ∈ LocInt w := by
    rw [mem_LocInt_iff_norm_le_one K, hϖ]
    exact inv_le_one_of_one_le₀ (one_lt_q_real K w).le
  have h : scaledNormTwoFn w ϖ (Matrix.diagonal ![1, 1]) u = 1 := by
    have hstd1 : stdMatFn w (Matrix.diagonal ![ϖ * 1, ϖ * 1]) u = 1 := by
      rw [stdMatFn_diagonal, mul_one]
      simp only [hϖint, hu, and_self, ↓reduceIte]
    rw [scaledNormTwoFn_diagonal, hstd1]
    simp only [mul_one, map_one, ↓reduceIte]
  rw [h, mul_one]

/-- On the support of the function of `S₂` (restricted to the diagonal), `|u q(y)| = 1`. -/
lemma log_norm_mul_s2MatFn_diagonal (ϖ : LocField w) (κ : ℝ) (a d u : LocField w) :
    Real.log ‖u * (a * d)‖ * s2MatFn w ϖ κ (Matrix.diagonal ![a, d]) u = 0 := by
  have hdet : (Matrix.diagonal ![a, d] : Matrix (Fin 2) (Fin 2) (LocField w)).det = a * d := by
    simp
  by_cases h : Valued.v (a * d) = 1 ∧ Valued.v u = 1
  · have hn : ‖u * (a * d)‖ = 1 := by
      rw [norm_mul, norm_eq_one_of_valued_eq_one (K := K) (w := w) h.1,
        norm_eq_one_of_valued_eq_one (K := K) (w := w) h.2, mul_one]
    rw [hn, Real.log_one, zero_mul]
  · have h1 : unitMatFn w (Matrix.diagonal ![a, d]) u = 0 := by
      have hn : ¬ ((∀ i j, (Matrix.diagonal ![a, d] :
          Matrix (Fin 2) (Fin 2) (LocField w)) i j ∈ LocInt w) ∧
          Valued.v (Matrix.diagonal ![a, d] : Matrix (Fin 2) (Fin 2) (LocField w)).det = 1 ∧
          Valued.v u = 1) := by
        rintro ⟨-, h2, h3⟩
        rw [hdet] at h2
        exact h ⟨h2, h3⟩
      simp only [unitMatFn, hn, ↓reduceIte]
    have h2 : scaledNormTwoFn w ϖ (Matrix.diagonal ![a, d]) u = 0 := by
      have hn : ¬ ((∀ i j, ϖ * (Matrix.diagonal ![a, d] :
          Matrix (Fin 2) (Fin 2) (LocField w)) i j ∈ LocInt w) ∧
          Valued.v (Matrix.diagonal ![a, d] : Matrix (Fin 2) (Fin 2) (LocField w)).det = 1 ∧
          Valued.v u = 1) := by
        rintro ⟨-, h2, h3⟩
        rw [hdet] at h2
        exact h ⟨h2, h3⟩
      simp only [scaledNormTwoFn, hn, ↓reduceIte]
    rw [s2MatFn, h1, h2, mul_zero, sub_zero, mul_zero]

/-- **The height-series part of Proposition 9.2 (2) at a place of `S₂`**:
`2 n_φ(y, u) log N_w + log |u q(y)|_w φ(y, u) = - 2 κ log N_w · 1_{ϖ⁻¹ (O_B)₂ × O^×}(y, u)` — not
`0`: Proposition 9.2 (2) holds there only if `c_φ(1, y, u)` equals the same quantity. -/
theorem two_mul_splitIntersection_s2MatFn_add_log (ϖ : LocField w) (hϖ : ‖ϖ‖ = (w.q : ℝ)⁻¹) (κ : ℝ)
    (a d u : LocField w) (ha : a ≠ 0) (hd : d ≠ 0) :
    2 * splitIntersection w (s2MatFn w ϖ κ) (Matrix.diagonal ![a, d]) u * Real.log (w.q : ℝ) +
        Real.log ‖u * (a * d)‖ * s2MatFn w ϖ κ (Matrix.diagonal ![a, d]) u =
      -(2 * κ * Real.log (w.q : ℝ)) * scaledNormTwoFn w ϖ (Matrix.diagonal ![a, d]) u := by
  rw [splitIntersection_s2MatFn w ϖ hϖ κ a d u ha hd, log_norm_mul_s2MatFn_diagonal]
  ring

end ERH.Colmez
