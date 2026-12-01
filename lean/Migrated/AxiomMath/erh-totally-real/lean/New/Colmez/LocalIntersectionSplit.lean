import New.Colmez.LocalCosetIntegral
import New.Colmez.ShellIntegral

/-!
# The local intersection number `n_φ` at a place split in the CM field, standard function

Yuan–Zhang, *On the averaged Colmez conjecture*, Lemma 8.7 (2) at a finite place `w` split in `E`
(so `B_w = M₂(K_w)`, `E_w = K_w × K_w` the diagonal, `q = det`, `U_w = GL₂(O_w)`), for the standard
function `φ = 1_{M₂(O_w)} ⊗ 1_{O_w^×}`.

In the source (Proposition 8.5, with the multiplicity functions of §8.2 at a split place)

`n_φ(y, u) = ½ ∑_{x ∈ (N(K_w) U_w ∖ U_w)/U_w} φ(y x, u) m_ν̄₁(x) + ½ ∑_{x ∈ (Nᵗ(K_w) U_w ∖ U_w)/U_w} φ(y x, u) m_ν̄₂(x)`,

`m_ν̄₁ (1 b; 0 1) = 1 / (N_w^{-v(b)-1} (N_w - 1))` for `b ∉ O_w`, and the same for `m_ν̄₂` on lower
triangular matrices. The classes `x U_w` are the classes of `b` in `K_w / O_w`, `b ∉ O_w`.

* `splitMultiplicity w b`: the number `1 / (N_w^{-v(b)-1} (N_w - 1)) = (|b| (1 - N_w⁻¹))⁻¹` for
  `b ∉ O_w`, and `0` for `b ∈ O_w` (the excluded class);
* `splitIntersection w φ y u`: the expression above, as a sum over `K_w / O_w`
  (`K_w ⧸ localScaledLattice K w 1`) — it is the source's `n_φ(y, u)` for `φ` invariant under
  right multiplication by `GL₂(O_w)`;
* `tsum_splitMultiplicity`: for `c ∈ O_w`, `c ≠ 0`:
  `(∑_{b ∈ K_w / O_w, c b ∈ O_w} m(b)) · log N_w = - log |c|` — the source's count
  `∑_{i=1}^{v(c)} |(p^{-i} ∖ p^{-i+1}) / O| / (N^{i-1} (N - 1)) = v(c)`;
* `splitIntersection_std`: **Lemma 8.7 (2), split case**: for `y = diag(a, d)`, `a, d ≠ 0`,

  `n_φ(y, u) · log N_w = - ½ log |a d|_w · φ(y, u)`, that is `n_φ(y, u) = φ(y, u) · ½ v(q(y))`.

What is NOT here: that `splitMultiplicity` is the intersection multiplicity of the two CM points on
the integral model (Proposition 8.5 of the source); it enters by the source's formula.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain MeasureTheory Matrix Set

variable {K : Type*} [Field K] [NumberField K] (w : FinPlace K)

open scoped Classical

/-- The multiplicity `m_ν̄ (1 b; 0 1) = 1 / (N_w^{-v(b)-1} (N_w - 1))` for `b ∉ O_w`; `0` on
`O_w`. -/
def splitMultiplicity (b : LocField w) : ℝ :=
  if b ∈ LocInt w then 0 else (‖b‖ * (1 - (w.q : ℝ)⁻¹))⁻¹

lemma splitMultiplicity_of_mem {b : LocField w} (hb : b ∈ LocInt w) :
    splitMultiplicity w b = 0 := by
  simp only [splitMultiplicity, hb, ↓reduceIte]

lemma splitMultiplicity_of_not_mem {b : LocField w} (hb : b ∉ LocInt w) :
    splitMultiplicity w b = (‖b‖ * (1 - (w.q : ℝ)⁻¹))⁻¹ := by
  simp only [splitMultiplicity, hb, ↓reduceIte]

/-- The multiplicity depends on the class modulo `O_w`. -/
lemma splitMultiplicity_add (b z : LocField w) (hz : z ∈ LocInt w) :
    splitMultiplicity w (b + z) = splitMultiplicity w b := by
  by_cases hb : b ∈ LocInt w
  · rw [splitMultiplicity_of_mem w hb, splitMultiplicity_of_mem w (add_mem hb hz)]
  · have hbz : b + z ∉ LocInt w := fun h ↦ hb (by simpa using sub_mem h hz)
    have h1 : ‖z‖ ≤ 1 := (mem_LocInt_iff_norm_le_one K).1 hz
    have h2 : 1 < ‖b‖ := not_le.1 fun h ↦ hb ((mem_LocInt_iff_norm_le_one K).2 h)
    have hn : ‖b + z‖ = ‖b‖ :=
      (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt (lt_of_le_of_lt h1 h2))).trans
        (max_eq_left (h1.trans h2.le))
    rw [splitMultiplicity_of_not_mem w hb, splitMultiplicity_of_not_mem w hbz, hn]

/-- **The sum of the multiplicities over the classes `b ∈ K_w / O_w` with `c b ∈ O_w`** is the
valuation of `c`: `(∑ m(b)) · log N_w = - log |c|`. -/
theorem tsum_splitMultiplicity (c : LocField w) (hc : c ∈ LocInt w) (hc0 : c ≠ 0) :
    (∑' x : LocField w ⧸ localScaledLattice K w 1,
        if c * Quotient.out x ∈ LocInt w then splitMultiplicity w (Quotient.out x) else 0) *
      Real.log (w.q : ℝ) = -Real.log ‖c‖ := by
  have hq1 := one_lt_q_real K w
  have hq0 := q_real_pos K w
  -- `|c| = q^{-M}`
  have hcn := norm_locField_eq_q_zpow hc0
  have hm : (Valued.v c).log ≤ 0 := by
    rw [← zpow_le_one_iff_right₀ hq1, ← hcn]
    exact (mem_LocInt_iff_norm_le_one K).1 hc
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (Valued.v c).log = -(M : ℤ) := ⟨(-(Valued.v c).log).toNat, by omega⟩
  rw [hM] at hcn
  -- the function on `K_w`
  set F : LocField w → ℂ := fun b ↦
    ((if c * b ∈ LocInt w then splitMultiplicity w b else 0 : ℝ) : ℂ) with hF
  have hper : ∀ x z : LocField w, z ∈ localScaledLattice K w 1 → F (x + z) = F x := by
    intro x z hz
    have hz' : z ∈ LocInt w := localScaledLattice_le w 1 hz
    have hiff : c * (x + z) ∈ LocInt w ↔ c * x ∈ LocInt w := by
      rw [mul_add]
      exact ⟨fun h ↦ by simpa using sub_mem h (mul_mem hc hz'), fun h ↦ add_mem h (mul_mem hc hz')⟩
    simp only [hF, hiff, splitMultiplicity_add w x z hz']
  -- the values on the shells
  let cst : ℕ → ℝ := fun k ↦ ((w.q : ℝ) ^ ((k : ℤ) + 1) * (1 - (w.q : ℝ)⁻¹))⁻¹
  have hval : ∀ b : LocField w, F b =
      ∑ k ∈ Finset.range M, (normShell K w ((k : ℤ) + 1)).indicator (fun _ ↦ (cst k : ℂ)) b := by
    intro b
    by_cases hb0 : b = 0
    · have h0 : F b = 0 := by
        simp only [hF, hb0, mul_zero, zero_mem, ↓reduceIte, splitMultiplicity_of_mem w (zero_mem _),
          Complex.ofReal_zero]
      rw [h0, Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (fun h ↦ ?_) _]
      have h1 : ‖b‖ = (w.q : ℝ) ^ ((k : ℤ) + 1) := h
      rw [hb0, norm_zero] at h1
      exact (zpow_pos hq0 _).ne h1
    have hbn := norm_locField_eq_q_zpow hb0
    set j : ℤ := (Valued.v b).log with hj
    have hmemb : b ∈ LocInt w ↔ j ≤ 0 := by
      rw [mem_LocInt_iff_norm_le_one K, hbn, zpow_le_one_iff_right₀ hq1]
    have hmemcb : c * b ∈ LocInt w ↔ j ≤ M := by
      rw [mem_LocInt_iff_norm_le_one K, norm_mul, hcn, hbn, ← zpow_add₀ hq0.ne',
        zpow_le_one_iff_right₀ hq1]
      omega
    have hshell (k : ℕ) : b ∈ normShell K w ((k : ℤ) + 1) ↔ j = (k : ℤ) + 1 := by
      change ‖b‖ = (w.q : ℝ) ^ ((k : ℤ) + 1) ↔ _
      rw [hbn]
      exact (zpow_right_injective₀ hq0 hq1.ne').eq_iff
    by_cases hj1 : 1 ≤ j ∧ j ≤ M
    · obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, j = (k₀ : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
      have hk₀M : k₀ ∈ Finset.range M := Finset.mem_range.2 (by omega)
      have hbO : b ∉ LocInt w := fun h ↦ by
        have := (hmemb.1 h)
        omega
      rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ Set.indicator_of_notMem (fun h ↦ hk ?_) _)
        (fun h ↦ absurd hk₀M h), Set.indicator_of_mem ((hshell k₀).2 hk₀)]
      · simp only [hF, (hmemcb.2 hj1.2), ↓reduceIte, splitMultiplicity_of_not_mem w hbO, cst]
        rw [hbn, hk₀]
      · have := (hshell k).1 h
        omega
    · have h0 : F b = 0 := by
        by_cases hcb : c * b ∈ LocInt w
        · have hbO : b ∈ LocInt w := hmemb.2 (by
            have := hmemcb.1 hcb
            omega)
          simp only [hF, hcb, ↓reduceIte, splitMultiplicity_of_mem w hbO, Complex.ofReal_zero]
        · simp only [hF, hcb, ↓reduceIte, Complex.ofReal_zero]
      rw [h0, Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (fun h ↦ hj1 ?_) _]
      have := (hshell k).1 h
      have := Finset.mem_range.1 hk
      omega
  -- the integral
  have hind (k : ℕ) : Integrable
      ((normShell K w ((k : ℤ) + 1)).indicator fun _ : LocField w ↦ (cst k : ℂ)) :=
    (integrable_indicator_iff (measurableSet_normShell K w _)).2
      (integrableOn_const (volume_normShell_ne_top K w _))
  have hFeq : F = fun b ↦
      ∑ k ∈ Finset.range M, (normShell K w ((k : ℤ) + 1)).indicator (fun _ ↦ (cst k : ℂ)) b :=
    funext hval
  have hint : Integrable F := by
    rw [hFeq]
    exact integrable_finsetSum _ fun k _ ↦ hind k
  have hI : ∫ b, F b = (M : ℂ) := by
    rw [hFeq, integral_finsetSum _ fun k _ ↦ hind k]
    have hterm (k : ℕ) : ∫ b, (normShell K w ((k : ℤ) + 1)).indicator
        (fun _ : LocField w ↦ (cst k : ℂ)) b = 1 := by
      rw [integral_indicator_const _ (measurableSet_normShell K w _), Complex.real_smul,
        volume_real_normShell, add_sub_cancel_right, ← Complex.ofReal_mul, ← Complex.ofReal_one]
      congr 1
      have h1 : (w.q : ℝ) ^ ((k : ℤ) + 1) = (w.q : ℝ) ^ (k : ℤ) * (w.q : ℝ) := by
        rw [zpow_add₀ hq0.ne', zpow_one]
      have hk0 : (w.q : ℝ) ^ (k : ℤ) ≠ 0 := (zpow_pos hq0 _).ne'
      simp only [cst]
      rw [h1]
      field_simp
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
  -- the sum over the cosets
  have hS := integral_eq_norm_mul_tsum_cosets one_ne_zero F hper hint
  rw [hI, Nat.cast_one, norm_one, Complex.ofReal_one, one_mul] at hS
  have hSr : (∑' x : LocField w ⧸ localScaledLattice K w 1,
      if c * Quotient.out x ∈ LocInt w then splitMultiplicity w (Quotient.out x) else 0) =
      (M : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum, ← hS]
    simp
  rw [hSr, hcn, _root_.zpow_neg, zpow_natCast, Real.log_inv, Real.log_pow, neg_neg]

/-- The standard function `1_{M₂(O_w)} ⊗ 1_{O_w^×}` on `M₂(K_w) × K_w^×`. -/
def stdMatFn (x : Matrix (Fin 2) (Fin 2) (LocField w)) (u : LocField w) : ℝ :=
  if (∀ i j, x i j ∈ LocInt w) ∧ Valued.v u = 1 then 1 else 0

/-- The local intersection number `n_φ(y, u)` at a place split in `E` (Yuan–Zhang, Proposition
8.5), for a function `φ` invariant under right multiplication by `GL₂(O_w)`:
`½ ∑_b φ(y (1 b; 0 1), u) m(b) + ½ ∑_b φ(y (1 0; b 1), u) m(b)`, `b` over `K_w / O_w`. -/
def splitIntersection (φ : Matrix (Fin 2) (Fin 2) (LocField w) → LocField w → ℝ)
    (y : Matrix (Fin 2) (Fin 2) (LocField w)) (u : LocField w) : ℝ :=
  1 / 2 * ∑' x : LocField w ⧸ localScaledLattice K w 1,
      φ (y * !![1, Quotient.out x; 0, 1]) u * splitMultiplicity w (Quotient.out x) +
    1 / 2 * ∑' x : LocField w ⧸ localScaledLattice K w 1,
      φ (y * !![1, 0; Quotient.out x, 1]) u * splitMultiplicity w (Quotient.out x)

lemma stdMatFn_diagonal (a d u : LocField w) :
    stdMatFn w (Matrix.diagonal ![a, d]) u =
      if a ∈ LocInt w ∧ d ∈ LocInt w ∧ Valued.v u = 1 then 1 else 0 := by
  have h : (∀ i j, (Matrix.diagonal ![a, d] : Matrix (Fin 2) (Fin 2) (LocField w)) i j ∈
      LocInt w) ↔ a ∈ LocInt w ∧ d ∈ LocInt w := by
    simp [Fin.forall_fin_two, zero_mem]
  simp only [stdMatFn, h, and_assoc]

lemma stdMatFn_diagonal_mul_upper (a d u b : LocField w) :
    stdMatFn w (Matrix.diagonal ![a, d] * !![1, b; 0, 1]) u =
      if a ∈ LocInt w ∧ d ∈ LocInt w ∧ Valued.v u = 1 then
        (if a * b ∈ LocInt w then 1 else 0) else 0 := by
  have h : (∀ i j, (Matrix.diagonal ![a, d] * !![1, b; 0, 1] :
      Matrix (Fin 2) (Fin 2) (LocField w)) i j ∈ LocInt w) ↔
      a ∈ LocInt w ∧ d ∈ LocInt w ∧ a * b ∈ LocInt w := by
    simp [Fin.forall_fin_two, zero_mem, Matrix.mul_apply, Fin.sum_univ_two]
    tauto
  simp only [stdMatFn, h]
  by_cases h1 : a ∈ LocInt w ∧ d ∈ LocInt w ∧ Valued.v u = 1
  · by_cases h2 : a * b ∈ LocInt w
    · simp [h1.1, h1.2.1, h1.2.2, h2]
    · simp [h1.1, h1.2.1, h1.2.2, h2]
  · have h3 : ¬ ((a ∈ LocInt w ∧ d ∈ LocInt w ∧ a * b ∈ LocInt w) ∧ Valued.v u = 1) :=
      fun h ↦ h1 ⟨h.1.1, h.1.2.1, h.2⟩
    simp only [h1, h3, ↓reduceIte]

lemma stdMatFn_diagonal_mul_lower (a d u b : LocField w) :
    stdMatFn w (Matrix.diagonal ![a, d] * !![1, 0; b, 1]) u =
      if a ∈ LocInt w ∧ d ∈ LocInt w ∧ Valued.v u = 1 then
        (if d * b ∈ LocInt w then 1 else 0) else 0 := by
  have h : (∀ i j, (Matrix.diagonal ![a, d] * !![1, 0; b, 1] :
      Matrix (Fin 2) (Fin 2) (LocField w)) i j ∈ LocInt w) ↔
      a ∈ LocInt w ∧ d ∈ LocInt w ∧ d * b ∈ LocInt w := by
    simp [Fin.forall_fin_two, zero_mem, Matrix.mul_apply, Fin.sum_univ_two]
    tauto
  simp only [stdMatFn, h]
  by_cases h1 : a ∈ LocInt w ∧ d ∈ LocInt w ∧ Valued.v u = 1
  · by_cases h2 : d * b ∈ LocInt w
    · simp [h1.1, h1.2.1, h1.2.2, h2]
    · simp [h1.1, h1.2.1, h1.2.2, h2]
  · have h3 : ¬ ((a ∈ LocInt w ∧ d ∈ LocInt w ∧ d * b ∈ LocInt w) ∧ Valued.v u = 1) :=
      fun h ↦ h1 ⟨h.1.1, h.1.2.1, h.2⟩
    simp only [h1, h3, ↓reduceIte]

/-- **Yuan–Zhang, Lemma 8.7 (2) at a place split in `E`, standard function**:
`n_φ(y, u) · log N_w = - ½ log |q(y)|_w · φ(y, u)` for `y = diag(a, d)`, that is
`n_φ(y, u) = φ(y, u) · ½ v(q(y))`. -/
theorem splitIntersection_std (a d u : LocField w) (ha : a ≠ 0) (hd : d ≠ 0) :
    splitIntersection w (stdMatFn w) (Matrix.diagonal ![a, d]) u * Real.log (w.q : ℝ) =
      -(1 / 2) * Real.log ‖a * d‖ * stdMatFn w (Matrix.diagonal ![a, d]) u := by
  rw [stdMatFn_diagonal]
  simp only [splitIntersection, stdMatFn_diagonal_mul_upper, stdMatFn_diagonal_mul_lower]
  by_cases h1 : a ∈ LocInt w ∧ d ∈ LocInt w ∧ Valued.v u = 1
  · have e1 : (∑' x : LocField w ⧸ localScaledLattice K w 1,
        (if a ∈ LocInt w ∧ d ∈ LocInt w ∧ Valued.v u = 1 then
          (if a * Quotient.out x ∈ LocInt w then (1 : ℝ) else 0) else 0) *
          splitMultiplicity w (Quotient.out x)) =
        ∑' x : LocField w ⧸ localScaledLattice K w 1,
          if a * Quotient.out x ∈ LocInt w then splitMultiplicity w (Quotient.out x) else 0 :=
      tsum_congr fun x ↦ by
        simp only [h1, and_self, ↓reduceIte]
        split_ifs <;> simp
    have e2 : (∑' x : LocField w ⧸ localScaledLattice K w 1,
        (if a ∈ LocInt w ∧ d ∈ LocInt w ∧ Valued.v u = 1 then
          (if d * Quotient.out x ∈ LocInt w then (1 : ℝ) else 0) else 0) *
          splitMultiplicity w (Quotient.out x)) =
        ∑' x : LocField w ⧸ localScaledLattice K w 1,
          if d * Quotient.out x ∈ LocInt w then splitMultiplicity w (Quotient.out x) else 0 :=
      tsum_congr fun x ↦ by
        simp only [h1, and_self, ↓reduceIte]
        split_ifs <;> simp
    have ta := tsum_splitMultiplicity w a h1.1 ha
    have td := tsum_splitMultiplicity w d h1.2.1 hd
    simp only [h1, and_self, ↓reduceIte] at e1 e2 ⊢
    rw [e1, e2, norm_mul, Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hd)]
    linear_combination (1 / 2 : ℝ) * ta + (1 / 2 : ℝ) * td
  · simp [h1]

end ERH.Colmez
