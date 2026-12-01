import New.Colmez.LocalIntertwining

/-!
# The local intertwining and Whittaker integrals at a general element of `SL₂(K_w)`

Yuan–Zhang §7.1 (YZZ Proposition 6.1 and 6.10), unramified finite place `w`: the Eisenstein
section of the standard function `φ⁰` of an unramified Weil datum `D` (dimension `2m`, character
`χ`),

`Φ_s(g) = δ(g)^s · r(g) φ⁰(0)`,   `g ∈ SL₂(K_w)`   (`WeilDatum.eisSecAt`),

satisfies `Φ_s(n(b) g) = Φ_s(g)`, `Φ_s(m(a) g) = χ(a) |a|^{s+m} Φ_s(g)`, `Φ_s(g κ) = Φ_s(g)` for
`κ ∈ SL₂(O_w)` (`eisSecAt_sl2N_mul`, `eisSecAt_sl2M_mul`, `IsUnramified.eisSecAt_mul_integral`).
Hence, for `g = n(b₀) m(a) κ` (every `g` is of this form: `exists_sl2_iwasawa`),

* **`IsUnramified.integral_eisSecAt_addChar`**:
  `∫ Φ_s(w n(b) g) ψ(-t b) db = χ(a) |a|^{2-s-m} ψ(t b₀) ∫ Φ_s(w n(b)) ψ(-t a² b) db`;
* **`IsUnramified.integral_eisSecAt`**: for `t = 0`, the intertwining integral at `g` is
  `χ(a) |a|^{2-s-m} · (1 - χ(ϖ) q^{-(s+m)}) / (1 - χ(ϖ) q^{-(s+m-1)})`;
* **`IsUnramified.integral_eisSecAt_eq`** (`m = 1`, the binary space): for every `g ∈ SL₂(K_w)`,
  `∫ Φ_s(w n(b) g) db = L(s, χ)/L(s+1, χ) · δ(g)^{-s} · r(g) φ⁰(0)`
  — the normalised intertwining integral is `δ(g)^{-s} r(g) φ⁰(0)`, as in
  "Decomposition of constant term" of Yuan–Zhang §7.1.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory Matrix Complex

namespace WeilDatum

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n : Type*} [Fintype n]
  (D : WeilDatum K w n)

/-- The Eisenstein section `Φ_s(g) = δ(g)^s · r(g) φ⁰(0)` on `SL₂(K_w)`. -/
def eisSecAt (s : ℂ) (g : SpecialLinearGroup (Fin 2) (LocField w)) : ℂ :=
  cexp (s * Real.log (nonarchDelta g.1)) *
    (D.weilRep g (stdVec K w n) : (n → LocField w) → ℂ) 0

lemma eisSec_eq_eisSecAt (s : ℂ) (b : LocField w) :
    D.eisSec s b = D.eisSecAt s (sl2W * sl2N b) := rfl

omit [Fintype n] in
lemma nonarchDelta_sl2_pos (g : SpecialLinearGroup (Fin 2) (LocField w)) :
    0 < nonarchDelta g.1 := by
  unfold nonarchDelta
  rw [g.det_coe, norm_one, Real.sqrt_one]
  refine div_pos one_pos (lt_max_iff.2 ?_)
  by_cases h : g.1 1 0 = 0
  · right
    refine norm_pos_iff.2 fun h1 ↦ ?_
    have h2 := g.det_coe
    rw [det_fin_two, h, h1] at h2
    simp at h2
  · left
    exact norm_pos_iff.2 h

/-- `Φ_s(n(b₀) g) = Φ_s(g)`. -/
theorem eisSecAt_sl2N_mul (s : ℂ) (b₀ : LocField w)
    (g : SpecialLinearGroup (Fin 2) (LocField w)) :
    D.eisSecAt s (sl2N b₀ * g) = D.eisSecAt s g := by
  unfold eisSecAt
  have hδ : nonarchDelta (sl2N b₀ * g).1 = nonarchDelta g.1 := by
    have h := nonarchDelta_upperTriangular_mul (1 : LocField w) b₀ 1 one_ne_zero g.1
    rw [norm_one, div_one, Real.sqrt_one, one_mul] at h
    exact h
  have hr : (D.weilRep (sl2N b₀ * g) (stdVec K w n) : (n → LocField w) → ℂ) 0 =
      (D.weilRep g (stdVec K w n) : (n → LocField w) → ℂ) 0 := by
    rw [map_mul, weilRep_sl2N]
    change localAddCharC K w (∑ i, b₀ * (D.s i : LocField w) * (0 : n → LocField w) i *
      (0 : n → LocField w) i) * _ = _
    simp
  rw [hδ, hr]

/-- `Φ_s(m(a) g) = χ(a) |a|^m |a|^s Φ_s(g)`. -/
theorem eisSecAt_sl2M_mul (s : ℂ) (a : (LocField w)ˣ)
    (g : SpecialLinearGroup (Fin 2) (LocField w)) :
    D.eisSecAt s (sl2M a * g) =
      D.chiC a * modC a ^ D.m * cexp (s * Real.log (haarMod K w a)) * D.eisSecAt s g := by
  unfold eisSecAt
  have ha : ‖(a : LocField w)‖ ≠ 0 := norm_ne_zero_iff.2 a.ne_zero
  have hδ : nonarchDelta (sl2M a * g).1 = haarMod K w a * nonarchDelta g.1 := by
    have h := nonarchDelta_upperTriangular_mul (a : LocField w) 0 (a : LocField w)⁻¹
      (inv_ne_zero a.ne_zero) g.1
    have h1 : √(‖(a : LocField w)‖ / ‖(a : LocField w)⁻¹‖) = ‖(a : LocField w)‖ := by
      rw [norm_inv, div_inv_eq_mul, ← sq, Real.sqrt_sq (norm_nonneg _)]
    rw [h1] at h
    rw [haarMod_eq_norm]
    have h2 : (sl2M a * g).1 = upperTriangularK (a : LocField w) 0 (a : LocField w)⁻¹ * g.1 := by
      change (sl2M a).1 * g.1 = _
      rw [sl2M_val]
      rfl
    rw [h2]
    exact h
  have hr : (D.weilRep (sl2M a * g) (stdVec K w n) : (n → LocField w) → ℂ) 0 =
      D.chiC a * modC a ^ D.m * (D.weilRep g (stdVec K w n) : (n → LocField w) → ℂ) 0 := by
    rw [map_mul, weilRep_sl2M]
    change D.chiC a * modC a ^ D.m *
      (D.weilRep g (stdVec K w n) : (n → LocField w) → ℂ)
        (fun i ↦ (a : LocField w) * (0 : n → LocField w) i) = _
    have h0 : (fun i ↦ (a : LocField w) * (0 : n → LocField w) i) = 0 := by
      funext i
      simp
    rw [h0]
  rw [hδ, hr, Real.log_mul (haarMod_pos K w a).ne' (nonarchDelta_sl2_pos g).ne']
  push_cast
  rw [mul_add, Complex.exp_add]
  ring

/-- `Φ_s(g κ) = Φ_s(g)` for `κ ∈ SL₂(O_w)`, at an unramified place. -/
theorem IsUnramified.eisSecAt_mul_integral {D : WeilDatum K w n} (h : D.IsUnramified) (s : ℂ)
    (g κ : SpecialLinearGroup (Fin 2) (LocField w)) (hκ : ∀ i j, κ i j ∈ LocInt w) :
    D.eisSecAt s (g * κ) = D.eisSecAt s g := by
  unfold eisSecAt
  have hδ : nonarchDelta (g * κ).1 = nonarchDelta g.1 := by
    refine nonarchDelta_mul_of_integral g.1 κ.1
      (fun i j ↦ (mem_LocInt_iff_norm_le_one K).1 (hκ i j)) ?_
    rw [κ.det_coe, norm_one]
  rw [hδ, map_mul, mul_apply_eq_comp, h.weilRep_stdVec κ hκ]

omit [Fintype n] in
/-- `w n(b) n(b₀) m(a) = m(a⁻¹) w n(a⁻² (b + b₀))`. -/
theorem sl2W_sl2N_mul_sl2N_sl2M (b b₀ : LocField w) (a : (LocField w)ˣ) :
    sl2W * sl2N b * (sl2N b₀ * sl2M a) =
      sl2M a⁻¹ * (sl2W * sl2N (((a⁻¹ * a⁻¹ : (LocField w)ˣ) : LocField w) * (b + b₀))) := by
  have hs := sl2Relations_self (F := LocField w)
  have hc : (a : LocField w) * a * (((a⁻¹ * a⁻¹ : (LocField w)ˣ) : LocField w) * (b + b₀)) =
      b + b₀ := by
    have ha : (a : LocField w) ≠ 0 := a.ne_zero
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  calc sl2W * sl2N b * (sl2N b₀ * sl2M a)
      = sl2W * (sl2N (b + b₀) * sl2M a) := by
        rw [hs.N_add]
        simp only [mul_assoc]
    _ = sl2W * (sl2M a *
          sl2N (((a⁻¹ * a⁻¹ : (LocField w)ˣ) : LocField w) * (b + b₀))) := by
        rw [hs.M_N a, hc]
    _ = sl2M a⁻¹ * (sl2W * sl2N (((a⁻¹ * a⁻¹ : (LocField w)ˣ) : LocField w) * (b + b₀))) := by
        rw [← mul_assoc, hs.W_M, mul_assoc]

/-- **The Whittaker integral at `g = n(b₀) m(a) κ`**, `κ ∈ SL₂(O_w)`:
`∫ Φ_s(w n(b) g) ψ(-t b) db = χ(a) |a|^{2-s-m} ψ(t b₀) ∫ Φ_s(w n(b)) ψ(-t a² b) db`. -/
theorem IsUnramified.integral_eisSecAt_addChar {D : WeilDatum K w n} (h : D.IsUnramified)
    (s : ℂ) (t b₀ : LocField w) (a : (LocField w)ˣ)
    (κ : SpecialLinearGroup (Fin 2) (LocField w)) (hκ : ∀ i j, κ i j ∈ LocInt w) :
    ∫ b : LocField w, D.eisSecAt s (sl2W * sl2N b * (sl2N b₀ * sl2M a * κ)) *
        localAddCharC K w (-t * b) =
      D.chiC a * (modC a)⁻¹ ^ D.m * cexp (-(s * Real.log (haarMod K w a))) *
        modC a ^ 2 * localAddCharC K w (t * b₀) *
        ∫ b : LocField w, D.eisSec s b * localAddCharC K w (-(t * a * a) * b) := by
  have ha : (a : LocField w) ≠ 0 := a.ne_zero
  obtain ⟨u, hu⟩ : ∃ u : (LocField w)ˣ, u = a⁻¹ * a⁻¹ := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : LocField w → ℂ, F = fun x ↦
      D.eisSec s x * localAddCharC K w (-(t * a * a) * x) := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℂ, C₁ = D.chiC a⁻¹ * modC a⁻¹ ^ D.m *
      cexp (s * Real.log (haarMod K w a⁻¹)) := ⟨_, rfl⟩
  have hint : ∀ b : LocField w, D.eisSecAt s (sl2W * sl2N b * (sl2N b₀ * sl2M a * κ)) *
      localAddCharC K w (-t * b) =
      C₁ * localAddCharC K w (t * b₀) * F ((u : LocField w) * (b + b₀)) := by
    intro b
    have e1 : sl2W * sl2N b * (sl2N b₀ * sl2M a * κ) =
        sl2M a⁻¹ * (sl2W * sl2N ((u : LocField w) * (b + b₀))) * κ := by
      rw [hu, ← sl2W_sl2N_mul_sl2N_sl2M]
      simp only [mul_assoc]
    rw [e1, h.eisSecAt_mul_integral _ _ κ hκ, eisSecAt_sl2M_mul, ← eisSec_eq_eisSecAt, hF, ← hC₁]
    have hψ : localAddCharC K w (-(t * a * a) * ((u : LocField w) * (b + b₀))) =
        localAddCharC K w (-t * b) * localAddCharC K w (-t * b₀) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      rw [hu, Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
      ring
    have hψ2 : localAddCharC K w (t * b₀) * localAddCharC K w (-t * b₀) = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    beta_reduce
    rw [hψ]
    generalize D.eisSec s ((u : LocField w) * (b + b₀)) = E
    generalize localAddCharC K w (-t * b) = p at hψ2 ⊢
    generalize localAddCharC K w (t * b₀) = p₁ at hψ2 ⊢
    generalize localAddCharC K w (-t * b₀) = p₂ at hψ2 ⊢
    linear_combination (-(C₁ * E * p)) * hψ2
  rw [integral_congr_ae (Filter.Eventually.of_forall hint), MeasureTheory.integral_const_mul,
    integral_add_right_eq_self (fun b ↦ F ((u : LocField w) * b)) b₀, integral_units_mul K w u F,
    hC₁, hF, hu, chiC_inv, modC_inv, haarMod_mul, haarMod_inv, Real.log_inv]
  have hm0 : modC (K := K) a ≠ 0 := modC_ne_zero a
  unfold modC at hm0 ⊢
  push_cast
  field_simp

/-- **The intertwining integral at `g = n(b₀) m(a) κ`**, `κ ∈ SL₂(O_w)`:
`∫ Φ_s(w n(b) g) db = χ(a) |a|^{2-s-m} (1 - χ(ϖ) q^{-(s+m)}) / (1 - χ(ϖ) q^{-(s+m-1)})`. -/
theorem IsUnramified.integral_eisSecAt {D : WeilDatum K w n} (h : D.IsUnramified) (s : ℂ)
    (hs : 1 < s.re + D.m) (b₀ : LocField w) (a : (LocField w)ˣ)
    (κ : SpecialLinearGroup (Fin 2) (LocField w)) (hκ : ∀ i j, κ i j ∈ LocInt w) :
    ∫ b : LocField w, D.eisSecAt s (sl2W * sl2N b * (sl2N b₀ * sl2M a * κ)) =
      D.chiC a * (modC a)⁻¹ ^ D.m * cexp (-(s * Real.log (haarMod K w a))) * modC a ^ 2 *
        ((1 - D.chiC (uniformizer w) * (w.q : ℂ) ^ (-(s + D.m))) /
          (1 - D.chiC (uniformizer w) * (w.q : ℂ) ^ (-(s + D.m - 1)))) := by
  have h0 := h.integral_eisSecAt_addChar s 0 b₀ a κ hκ
  simp only [neg_zero, zero_mul, AddChar.map_zero_eq_one, mul_one] at h0
  rw [h0, h.integral_intertwining_eq_euler s hs]

omit [Fintype n] in
/-- The entries of `n(b₀) m(a) κ`. -/
lemma sl2N_sl2M_mul_apply (b₀ : LocField w) (a : (LocField w)ˣ)
    (κ : SpecialLinearGroup (Fin 2) (LocField w)) :
    (sl2N b₀ * sl2M a * κ).1 0 0 = (a : LocField w) * κ.1 0 0 + b₀ * (a : LocField w)⁻¹ * κ.1 1 0 ∧
    (sl2N b₀ * sl2M a * κ).1 0 1 = (a : LocField w) * κ.1 0 1 + b₀ * (a : LocField w)⁻¹ * κ.1 1 1 ∧
    (sl2N b₀ * sl2M a * κ).1 1 0 = (a : LocField w)⁻¹ * κ.1 1 0 ∧
    (sl2N b₀ * sl2M a * κ).1 1 1 = (a : LocField w)⁻¹ * κ.1 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [sl2_mul_apply, sl2N_val, sl2M_val]

/-- The matrix `(0 -1; 1 c)`. -/
def sl2K (c : LocField w) : SpecialLinearGroup (Fin 2) (LocField w) :=
  ⟨!![0, -1; 1, c], by simp [det_fin_two]⟩

omit [Fintype n] in
lemma sl2K_val (c : LocField w) : (sl2K c).1 = !![0, -1; 1, c] := rfl

omit [Fintype n] in
/-- **Iwasawa decomposition of `SL₂(K_w)`**: every element is `n(b₀) m(a) κ` with
`κ ∈ SL₂(O_w)`. -/
theorem exists_sl2_iwasawa (g : SpecialLinearGroup (Fin 2) (LocField w)) :
    ∃ (b₀ : LocField w) (a : (LocField w)ˣ) (κ : SpecialLinearGroup (Fin 2) (LocField w)),
      (∀ i j, κ i j ∈ LocInt w) ∧ g = sl2N b₀ * sl2M a * κ := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← det_fin_two]
    exact g.2
  by_cases hrt : Valued.v (g.1 1 0) ≤ Valued.v (g.1 1 1)
  · -- `|r| ≤ |t|`: `g = n(q/t) m(t⁻¹) (1 0; r/t 1)`
    have ht : g.1 1 1 ≠ 0 := by
      intro h0
      rw [h0, map_zero, le_zero_iff, map_eq_zero] at hrt
      rw [h0, hrt] at hdet
      simp at hdet
    refine ⟨g.1 0 1 / g.1 1 1, (Units.mk0 (g.1 1 1) ht)⁻¹, sl2L (g.1 1 0 / g.1 1 1), ?_, ?_⟩
    · intro i j
      have h1 : g.1 1 0 / g.1 1 1 ∈ LocInt w := by
        rw [mem_LocInt, map_div₀]
        exact div_le_one_of_le₀ hrt bot_le
      change (sl2L (g.1 1 0 / g.1 1 1)).1 i j ∈ LocInt w
      rw [sl2L_val]
      fin_cases i <;> fin_cases j
      · exact one_mem _
      · exact zero_mem _
      · exact h1
      · exact one_mem _
    · obtain ⟨e00, e01, e10, e11⟩ := sl2N_sl2M_mul_apply (g.1 0 1 / g.1 1 1)
        (Units.mk0 (g.1 1 1) ht)⁻¹ (sl2L (g.1 1 0 / g.1 1 1))
      simp only [sl2L_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv, of_apply,
        cons_val_zero, cons_val_one, cons_val', cons_val_fin_one] at e00 e01 e10 e11
      refine sl2_ext ?_ ?_ ?_ ?_
      · rw [e00]
        field_simp
        linear_combination hdet
      · rw [e01]
        field_simp
        ring
      · rw [e10]
        field_simp
      · rw [e11]
        simp
  · -- `|t| < |r|`: `g = n(p/r) m(r⁻¹) (0 -1; 1 t/r)`
    have hrt' : Valued.v (g.1 1 1) < Valued.v (g.1 1 0) := not_le.1 hrt
    have hr : g.1 1 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hrt'
      exact not_lt_bot hrt'
    refine ⟨g.1 0 0 / g.1 1 0, (Units.mk0 (g.1 1 0) hr)⁻¹, sl2K (g.1 1 1 / g.1 1 0), ?_, ?_⟩
    · intro i j
      have h1 : g.1 1 1 / g.1 1 0 ∈ LocInt w := by
        rw [mem_LocInt, map_div₀]
        exact div_le_one_of_le₀ hrt'.le bot_le
      change (sl2K (g.1 1 1 / g.1 1 0)).1 i j ∈ LocInt w
      rw [sl2K_val]
      fin_cases i <;> fin_cases j
      · exact zero_mem _
      · exact neg_mem (one_mem _)
      · exact one_mem _
      · exact h1
    · obtain ⟨e00, e01, e10, e11⟩ := sl2N_sl2M_mul_apply (g.1 0 0 / g.1 1 0)
        (Units.mk0 (g.1 1 0) hr)⁻¹ (sl2K (g.1 1 1 / g.1 1 0))
      simp only [sl2K_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv, of_apply,
        cons_val_zero, cons_val_one, cons_val', cons_val_fin_one] at e00 e01 e10 e11
      refine sl2_ext ?_ ?_ ?_ ?_
      · rw [e00]
        field_simp
        ring
      · rw [e01]
        field_simp
        linear_combination (-1 : LocField w) * hdet
      · rw [e10]
        simp
      · rw [e11]
        field_simp

/-- **The normalised intertwining integral of the binary space is `δ(g)^{-s} r(g) φ⁰(0)`**
(`m = 1`, unramified place): for every `g ∈ SL₂(K_w)`,
`∫ Φ_s(w n(b) g) db = (1 - χ(ϖ) q^{-(s+1)}) / (1 - χ(ϖ) q^{-s}) · δ(g)^{-s} · r(g) φ⁰(0)`. -/
theorem IsUnramified.integral_eisSecAt_eq {D : WeilDatum K w n} (h : D.IsUnramified)
    (hm : D.m = 1) (s : ℂ) (hs : 0 < s.re) (g : SpecialLinearGroup (Fin 2) (LocField w)) :
    ∫ b : LocField w, D.eisSecAt s (sl2W * sl2N b * g) =
      (1 - D.chiC (uniformizer w) * (w.q : ℂ) ^ (-(s + 1))) /
          (1 - D.chiC (uniformizer w) * (w.q : ℂ) ^ (-s)) *
        (cexp (-(s * Real.log (nonarchDelta g.1))) *
          (D.weilRep g (stdVec K w n) : (n → LocField w) → ℂ) 0) := by
  obtain ⟨b₀, a, κ, hκ, rfl⟩ := exists_sl2_iwasawa g
  have hs' : 1 < s.re + D.m := by
    rw [hm]
    simp only [Nat.cast_one]
    linarith
  rw [h.integral_eisSecAt s hs' b₀ a κ hκ, hm]
  -- `δ(g) = |a|` and `r(g) φ⁰(0) = χ(a) |a|`
  have h1 := D.eisSecAt_sl2N_mul 0 b₀ (sl2M a * κ)
  have h2 := D.eisSecAt_sl2M_mul 0 a κ
  have h3 := h.eisSecAt_mul_integral 0 1 κ hκ
  have h4 : D.eisSecAt 0 1 = 1 := by
    unfold eisSecAt
    rw [map_one, zero_mul, Complex.exp_zero, one_mul]
    change stdSchwartz K w n 0 = 1
    exact stdSchwartz_of_mem fun i ↦ zero_mem _
  rw [one_mul] at h3
  rw [h3, h4, mul_one, zero_mul, Complex.exp_zero, mul_one, hm] at h2
  have hval : (D.weilRep (sl2N b₀ * sl2M a * κ) (stdVec K w n) : (n → LocField w) → ℂ) 0 =
      D.chiC a * modC a ^ 1 := by
    have h5 : D.eisSecAt 0 (sl2N b₀ * sl2M a * κ) =
        (D.weilRep (sl2N b₀ * sl2M a * κ) (stdVec K w n) : (n → LocField w) → ℂ) 0 := by
      unfold eisSecAt
      rw [zero_mul, Complex.exp_zero, one_mul]
    rw [← h5, mul_assoc, h1, h2]
  have hδ : nonarchDelta (sl2N b₀ * sl2M a * κ).1 = haarMod K w a := by
    have e1 : nonarchDelta (sl2N b₀ * sl2M a * κ).1 = nonarchDelta (sl2N b₀ * sl2M a).1 :=
      nonarchDelta_mul_of_integral _ κ.1
        (fun i j ↦ (mem_LocInt_iff_norm_le_one K).1 (hκ i j)) (by rw [κ.det_coe, norm_one])
    have e2 := nonarchDelta_upperTriangular_mul (1 : LocField w) b₀ 1 one_ne_zero
      (upperTriangularK (a : LocField w) 0 (a : LocField w)⁻¹)
    rw [norm_one, div_one, Real.sqrt_one, one_mul] at e2
    have e3 := nonarchDelta_upperTriangular (a : LocField w) 0 (a : LocField w)⁻¹
      (inv_ne_zero a.ne_zero)
    have e4 : √(‖(a : LocField w)‖ / ‖(a : LocField w)⁻¹‖) = ‖(a : LocField w)‖ := by
      rw [norm_inv, div_inv_eq_mul, ← sq, Real.sqrt_sq (norm_nonneg _)]
    rw [e4] at e3
    have e6 : (sl2N b₀ * sl2M a).1 =
        upperTriangularK (1 : LocField w) b₀ 1 *
          upperTriangularK (a : LocField w) 0 (a : LocField w)⁻¹ := by
      change (sl2N b₀).1 * (sl2M a).1 = _
      rw [sl2M_val]
      rfl
    rw [e1, haarMod_eq_norm, e6]
    exact e2.trans e3
  rw [hval, hδ]
  have hm0 : modC (K := K) a ≠ 0 := modC_ne_zero a
  simp only [Nat.cast_one, add_sub_cancel_right, pow_one]
  field_simp

end WeilDatum

end ERH.Colmez
