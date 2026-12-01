import Lib.GroupScheme.Cubical.QuadraticLaw

/-!
# Realising series on several copies of a cubical frame

For a cubical frame `(θ, x)` (`Cubical.CubicalFrame`) and a finite family of copies `ρ`, the
*power-one module* on the copies is the set of series `(∏ r, θ(z_r)) · g(x(z_r))` with `g`
integral.  This file shows which series in one or two sets of variables are restrictions of
elements of this module to a line or a plane with coefficients that are limits of natural numbers.

## Main results

* `Cubical.CubicalFrame.prod_scale_mem`: if `∑ (b r)² = 0` then `∏ r, θ(b r • z)` is integral in
  the parameters `x(z)`.
* `Cubical.CubicalFrame.exists_diag`: every series integral in the parameters `x(z)` is the
  restriction of an element of the power-one module to the line `z_r = b r • z`
  (if `∑ (b r)² = 0` and `∑ d r * b r = 1`).
* `Cubical.CubicalFrame.exists_poincare`: the series `θ(z₀+z₁)/(θ(z₀)θ(z₁))` is the restriction
  of an element of the power-one module to the plane `z_r = c r 0 • z₀ + c r 1 • z₁`
  (if `∑ (c r 0)² = ∑ (c r 1)² = 0`, `∑ c r 0 * c r 1 = 1` and the plane has a linear
  retraction `d`).
-/

open MvPowerSeries Filter Topology

open scoped MvPowerSeries.WithPiTopology

namespace Cubical

section FiveCopy

variable {Φ K : Type*} [Field K] [CharZero K] [Finite Φ]
  [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] [FirstCountableTopology K]
  {R : Subring K} {θ : MvPowerSeries Φ K} {x : Φ → MvPowerSeries Φ K}
  {ρ : Type*} [Fintype ρ]

/-- If `∑ (b r)² = 0`, the product `∏ r, θ(b r • z)` is integral in the parameters. -/
theorem CubicalFrame.prod_scale_mem (H : CubicalFrame R θ x) (b : ρ → K)
    (hb : ∀ r, b r ∈ natClosure K) (h0 : ∑ r, b r ^ 2 = 0) :
    ∏ r, θ.subst (fun τ ↦ b r • (MvPowerSeries.X τ : MvPowerSeries Φ K)) ∈
      (intHom R H.x_zero).range := by
  classical
  obtain ⟨w, hw, hprod⟩ := H.prod_law (fun r ↦ (![b r, 0] : Fin 2 → K))
    (fun r ↦ vec2_mem_natClosure (hb r) (zero_mem _)) 0 0 0 (by simpa using h0) (by simp)
    (by simp)
  simp only [pow_zero, one_mul] at hprod
  let π : Φ × Fin 2 → MvPowerSeries Φ K := fun s ↦ if s.2 = 0 then MvPowerSeries.X s.1 else 0
  have hπ0 : ∀ s, constantCoeff (π s) = 0 := by
    intro s
    by_cases h : s.2 = 0 <;> simp [π, h]
  have hsπ := hasSubst_of_constantCoeff_zero hπ0
  have hmem : (w : MvPowerSeries (Φ × Fin 2) K).subst π ∈ (intHom R H.x_zero).range := by
    refine subst_mem_range_intHom R H.x_zero (constantCoeff_copies H.x_zero (Fin 2)) hπ0 ?_ hw.2
    rintro ⟨τ, i⟩
    rw [copies, subst_rename _ hsπ]
    by_cases hi : i = 0
    · subst hi
      have : (π ∘ fun τ' ↦ (τ', (0 : Fin 2))) = MvPowerSeries.X := by
        funext τ'
        simp [π]
      rw [this, subst_self]
      exact frame_mem_range_intHom R H.x_zero τ
    · have : (π ∘ fun τ' ↦ (τ', i)) = 0 := by
        funext τ'
        simp [π, hi]
      rw [this, subst_zero_of_constantCoeff_zero (H.x_zero τ)]
      exact zero_mem _
  have key : ∀ r, (Q θ (![b r, 0] : Fin 2 → K)).subst π =
      θ.subst (fun τ ↦ b r • (MvPowerSeries.X τ : MvPowerSeries Φ K)) := by
    intro r
    rw [Q, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_lin _)) hsπ]
    congr 1
    funext τ
    rw [lin_subst hsπ]
    simp [π]
  have hc := congrArg Units.val hprod
  simp only [Units.coe_prod, coe_Qu] at hc
  rw [← hc, ← coe_substAlgHom hsπ, map_prod] at hmem
  simp_rw [coe_substAlgHom hsπ, key] at hmem
  exact hmem

/-- **Restriction to a line.** If `∑ (b r)² = 0` and `∑ d r * b r = 1`, every series integral
in the parameters of one copy is the restriction to the line `z_r = b r • z` of
`(∏ r, θ(z_r)) · G(x(z_r))` for an integral `G`. -/
theorem CubicalFrame.exists_diag (H : CubicalFrame R θ x) (b d : ρ → K)
    (hb : ∀ r, b r ∈ natClosure K) (hd : ∀ r, d r ∈ natClosure K)
    (h0 : ∑ r, b r ^ 2 = 0) (h1 : ∑ r, d r * b r = 1) (g : MvPowerSeries Φ R) :
    ∃ G : MvPowerSeries (Φ × ρ) R,
      ((∏ r, rename (fun τ ↦ (τ, r)) θ) * intHom R (constantCoeff_copies H.x_zero ρ) G).subst
          (fun y : Φ × ρ ↦ b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries Φ K)) =
        intHom R H.x_zero g := by
  classical
  obtain ⟨y, hy, hxy, -⟩ := H.inverse
  obtain ⟨v', hv'⟩ := H.prod_scale_mem b hb h0
  have hv1 : constantCoeff v' = 1 := by
    have h := constantCoeff_intHom R H.x_zero v'
    have hconst : ∀ r, constantCoeff
        (θ.subst (fun τ ↦ b r • (MvPowerSeries.X τ : MvPowerSeries Φ K))) = 1 := fun r ↦ by
      rw [constantCoeff_subst_of_zero (fun τ ↦ by simp), H.theta_one]
    rw [hv', map_prod] at h
    simp only [hconst, Finset.prod_const_one] at h
    exact R.subtype_injective (by rw [← h, map_one])
  have hvu : IsUnit v' := by
    rw [isUnit_iff_constantCoeff, hv1]
    exact isUnit_one
  obtain ⟨h, hh⟩ := hvu.exists_right_inv
  obtain ⟨G, hG⟩ : (intHom R H.x_zero (g * h)).subst (lin d) ∈
      (intHom R (constantCoeff_copies H.x_zero ρ)).range :=
    subst_mem_range_intHom R _ H.x_zero (constantCoeff_lin d)
      (fun τ ↦ subst_lin_mem R H.x_zero H.closed H.group hy hxy d
        (fun r ↦ mem_natClosure_iff.1 (hd r)) τ) ⟨g * h, rfl⟩
  refine ⟨G, ?_⟩
  let δ : Φ × ρ → MvPowerSeries Φ K := fun y ↦ b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries Φ K)
  have hδ0 : ∀ s, constantCoeff (δ s) = 0 := fun s ↦ by simp [δ]
  have hsδ := hasSubst_of_constantCoeff_zero hδ0
  have e1 : (∏ r, rename (fun τ ↦ (τ, r)) θ).subst δ =
      ∏ r, θ.subst (fun τ ↦ b r • (MvPowerSeries.X τ : MvPowerSeries Φ K)) := by
    rw [← coe_substAlgHom hsδ, map_prod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [coe_substAlgHom hsδ, subst_rename _ hsδ]
    rfl
  have e2 : ((intHom R H.x_zero (g * h)).subst (lin d)).subst δ = intHom R H.x_zero (g * h) := by
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_lin d)) hsδ]
    have : (fun τ ↦ (lin d τ).subst δ) = (MvPowerSeries.X : Φ → MvPowerSeries Φ K) := by
      funext τ
      rw [lin_subst hsδ]
      simp only [δ, smul_smul, ← Finset.sum_smul, h1, one_smul]
    rw [this, subst_self]
    rfl
  change ((∏ r, rename (fun τ ↦ (τ, r)) θ) * intHom R _ G).subst δ = _
  rw [subst_mul hsδ, hG, e1, e2, ← hv', ← map_mul]
  congr 1
  rw [mul_left_comm, hh, mul_one]

/-- **Restriction to a plane.** If `∑ (c r 0)² = ∑ (c r 1)² = 0`, `∑ c r 0 * c r 1 = 1` and
`d` is a linear retraction of the plane `z_r = c r 0 • z₀ + c r 1 • z₁`, then
`θ(z₀+z₁)/(θ(z₀)θ(z₁))` is the restriction to this plane of `(∏ r, θ(z_r)) · G(x(z_r))` for an
integral `G`. -/
theorem CubicalFrame.exists_poincare (H : CubicalFrame R θ x) (c : ρ → Fin 2 → K)
    (d : Fin 2 → ρ → K) (hc : ∀ r i, c r i ∈ natClosure K) (hd : ∀ i r, d i r ∈ natClosure K)
    (h00 : ∑ r, c r 0 ^ 2 = 0) (h11 : ∑ r, c r 1 ^ 2 = 0) (h01 : ∑ r, c r 0 * c r 1 = 1)
    (hdc : ∀ i j, ∑ r, d i r * c r j = if i = j then 1 else 0) :
    ∃ G : MvPowerSeries (Φ × ρ) R,
      ((∏ r, rename (fun τ ↦ (τ, r)) θ) * intHom R (constantCoeff_copies H.x_zero ρ) G).subst
          (linMap c) * (Q θ (![1, 0] : Fin 2 → K) * Q θ (![0, 1] : Fin 2 → K)) =
        Q θ (![1, 1] : Fin 2 → K) := by
  classical
  obtain ⟨y, hy, hxy, -⟩ := H.inverse
  have hθ := H.theta_one
  obtain ⟨w, hw, hprod⟩ := H.prod_law c hc 0 0 1 (by simpa using h00) (by simpa using h11)
    (by simpa using h01)
  simp only [pow_zero, one_mul, pow_one] at hprod
  have hwi := (inv_mem hw).2
  obtain ⟨G, hG⟩ : ((w⁻¹ : (MvPowerSeries (Φ × Fin 2) K)ˣ) : MvPowerSeries (Φ × Fin 2) K).subst
      (linMap d) ∈ (intHom R (constantCoeff_copies H.x_zero ρ)).range :=
    subst_mem_range_intHom R _ (constantCoeff_copies H.x_zero (Fin 2)) (constantCoeff_linMap d)
      (copies_subst_linMap_mem R H.x_zero H.closed H.group hy hxy d
        (fun i r ↦ mem_natClosure_iff.1 (hd i r))) hwi
  refine ⟨G, ?_⟩
  have hsc : HasSubst (linMap (Φ := Φ) c) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_linMap c)
  have hsd : HasSubst (linMap (Φ := Φ) d) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_linMap d)
  have e1 : (∏ r, rename (fun τ ↦ (τ, r)) θ).subst (linMap c) = ∏ r, Q θ (c r) := by
    rw [← coe_substAlgHom hsc, map_prod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [coe_substAlgHom hsc, subst_rename _ hsc]
    rfl
  have e2 : (((w⁻¹ : (MvPowerSeries (Φ × Fin 2) K)ˣ) : MvPowerSeries (Φ × Fin 2) K).subst
      (linMap d)).subst (linMap c) = ((w⁻¹ : (MvPowerSeries (Φ × Fin 2) K)ˣ) :
        MvPowerSeries (Φ × Fin 2) K) := by
    rw [subst_comp_subst_apply hsd hsc]
    have : (fun s ↦ (linMap (Φ := Φ) d s).subst (linMap c)) =
        (MvPowerSeries.X : Φ × Fin 2 → MvPowerSeries (Φ × Fin 2) K) := by
      funext ⟨τ, i⟩
      rw [linMap, lin_subst_linMap]
      simp only [hdc, lin, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
    rw [this, subst_self]
    rfl
  rw [subst_mul hsc, hG, e1, e2]
  have hu : (∏ r, Qu hθ (c r)) * w⁻¹ *
      (Qu hθ (![1, 0] : Fin 2 → K) * Qu hθ (![0, 1] : Fin 2 → K)) =
      Qu hθ (![1, 1] : Fin 2 → K) := by
    rw [hprod, mul_inv_cancel_right, div_div, div_mul_cancel]
  have := congrArg Units.val hu
  simpa only [Units.val_mul, Units.coe_prod, coe_Qu] using this

omit [CharZero K] [Finite Φ] [T2Space K] [FirstCountableTopology K] in
theorem vec5_mem_natClosure {a₀ a₁ a₂ a₃ a₄ : K} (h₀ : a₀ ∈ natClosure K)
    (h₁ : a₁ ∈ natClosure K) (h₂ : a₂ ∈ natClosure K) (h₃ : a₃ ∈ natClosure K)
    (h₄ : a₄ ∈ natClosure K) (r : Fin 5) : (![a₀, a₁, a₂, a₃, a₄] : Fin 5 → K) r ∈ natClosure K := by
  fin_cases r
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

/-- **Five copies, a line.** With four limits of natural numbers `b` such that
`∑ (b r)² = -1`: every series integral in the parameters of one copy is the restriction to the
line `(b₀ z, b₁ z, b₂ z, b₃ z, z)` of `θ(z₀) ⋯ θ(z₄) · G(x(z₀), …, x(z₄))` with `G` integral. -/
theorem CubicalFrame.exists_diag_five (H : CubicalFrame R θ x) (b : Fin 4 → K)
    (hb : ∀ r, b r ∈ natClosure K) (hsq : ∑ r, b r ^ 2 = -1) (g : MvPowerSeries Φ R) :
    ∃ G : MvPowerSeries (Φ × Fin 5) R,
      ((∏ r, rename (fun τ ↦ (τ, r)) θ) *
          intHom R (constantCoeff_copies H.x_zero (Fin 5)) G).subst
          (fun y : Φ × Fin 5 ↦ (![b 0, b 1, b 2, b 3, 1] : Fin 5 → K) y.2 •
            (MvPowerSeries.X y.1 : MvPowerSeries Φ K)) =
        intHom R H.x_zero g := by
  rw [Fin.sum_univ_four] at hsq
  refine H.exists_diag (![b 0, b 1, b 2, b 3, 1] : Fin 5 → K) (![0, 0, 0, 0, 1] : Fin 5 → K)
    (vec5_mem_natClosure (hb 0) (hb 1) (hb 2) (hb 3) (one_mem _))
    (vec5_mem_natClosure (zero_mem _) (zero_mem _) (zero_mem _) (zero_mem _) (one_mem _))
    ?_ ?_ g
  · simp only [Fin.sum_univ_five]
    simp only [Matrix.cons_val]
    linear_combination hsq
  · simp [Fin.sum_univ_five]

/-- **Five copies, a plane.** With four limits of natural numbers `b` such that
`∑ (b r)² = -1`, the first two columns of the quaternion matrix of `b` and a fifth row `(1, 1)`
give coefficients `c₁`, `c₂` such that `θ(z₀+z₁)/(θ(z₀)θ(z₁))` is the restriction to the plane
`z_r = c₁ r • z₀ + c₂ r • z₁` of `θ(z₀) ⋯ θ(z₄) · G(x(z₀), …, x(z₄))` with `G` integral. -/
theorem CubicalFrame.exists_poincare_five (H : CubicalFrame R θ x) (b : Fin 4 → K)
    (hb : ∀ r, b r ∈ natClosure K) (hsq : ∑ r, b r ^ 2 = -1) :
    ∃ G : MvPowerSeries (Φ × Fin 5) R,
      ((∏ r, rename (fun τ ↦ (τ, r)) θ) *
          intHom R (constantCoeff_copies H.x_zero (Fin 5)) G).subst
          (fun y : Φ × Fin 5 ↦
            (![b 0, b 1, b 2, b 3, 1] : Fin 5 → K) y.2 •
              (MvPowerSeries.X (y.1, (0 : Fin 2)) : MvPowerSeries (Φ × Fin 2) K) +
            (![-b 1, b 0, b 3, -b 2, 1] : Fin 5 → K) y.2 •
              (MvPowerSeries.X (y.1, (1 : Fin 2)) : MvPowerSeries (Φ × Fin 2) K)) *
          (Q θ (![1, 0] : Fin 2 → K) * Q θ (![0, 1] : Fin 2 → K)) =
        Q θ (![1, 1] : Fin 2 → K) := by
  rw [Fin.sum_univ_four] at hsq
  have hn : ∀ r, -b r ∈ natClosure K := fun r ↦ by
    have := mul_mem H.neg_one (hb r)
    simpa using this
  let c₁ : Fin 5 → K := ![b 0, b 1, b 2, b 3, 1]
  let c₂ : Fin 5 → K := ![-b 1, b 0, b 3, -b 2, 1]
  let c : Fin 5 → Fin 2 → K := fun r ↦ ![c₁ r, c₂ r]
  let d : Fin 2 → Fin 5 → K := ![![-b 0, -b 1, -b 2, -b 3, 0], ![b 1, -b 0, -b 3, b 2, 0]]
  have hc₁ : ∀ r, c₁ r ∈ natClosure K :=
    vec5_mem_natClosure (hb 0) (hb 1) (hb 2) (hb 3) (one_mem _)
  have hc₂ : ∀ r, c₂ r ∈ natClosure K :=
    vec5_mem_natClosure (hn 1) (hb 0) (hb 3) (hn 2) (one_mem _)
  have hd : ∀ i r, d i r ∈ natClosure K := by
    intro i
    fin_cases i
    · exact vec5_mem_natClosure (hn 0) (hn 1) (hn 2) (hn 3) (zero_mem _)
    · exact vec5_mem_natClosure (hb 1) (hn 0) (hn 3) (hb 2) (zero_mem _)
  obtain ⟨G, hG⟩ := H.exists_poincare c d (fun r ↦ vec2_mem_natClosure (hc₁ r) (hc₂ r)) hd
    (by
      simp only [c, c₁, Fin.sum_univ_five, Matrix.cons_val]
      linear_combination hsq)
    (by
      simp only [c, c₂, Fin.sum_univ_five, Matrix.cons_val]
      linear_combination hsq)
    (by
      simp only [c, c₁, c₂, Fin.sum_univ_five, Matrix.cons_val]
      ring)
    (by
      intro i j
      fin_cases i <;> fin_cases j
      · have : (∑ r, d 0 r * c r 0) = -(b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2) := by
          simp only [c, c₁, d, Fin.sum_univ_five, Matrix.cons_val]
          ring
        simpa [hsq] using this
      · have : (∑ r, d 0 r * c r 1) = 0 := by
          simp only [c, c₂, d, Fin.sum_univ_five, Matrix.cons_val]
          ring
        simpa using this
      · have : (∑ r, d 1 r * c r 0) = 0 := by
          simp only [c, c₁, d, Fin.sum_univ_five, Matrix.cons_val]
          ring
        simpa using this
      · have : (∑ r, d 1 r * c r 1) = -(b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2) := by
          simp only [c, c₂, d, Fin.sum_univ_five, Matrix.cons_val]
          ring
        simpa [hsq] using this)
  refine ⟨G, ?_⟩
  have e : (fun y : Φ × Fin 5 ↦
      (![b 0, b 1, b 2, b 3, 1] : Fin 5 → K) y.2 •
        (MvPowerSeries.X (y.1, (0 : Fin 2)) : MvPowerSeries (Φ × Fin 2) K) +
      (![-b 1, b 0, b 3, -b 2, 1] : Fin 5 → K) y.2 •
        (MvPowerSeries.X (y.1, (1 : Fin 2)) : MvPowerSeries (Φ × Fin 2) K)) = linMap c := by
    funext y
    simp [linMap, lin, Fin.sum_univ_two, c, c₁, c₂]
  rw [e]
  exact hG

omit [CharZero K] [Finite Φ] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
  [FirstCountableTopology K] in
/-- The frame map on a constant multiple. -/
theorem intHom_C_mul {σ : Type*} [Finite σ] {X : σ → MvPowerSeries σ K}
    (hX : ∀ s, constantCoeff (X s) = 0) (a : R) (G : MvPowerSeries σ R) :
    intHom R hX (C a * G) = C (a : K) * intHom R hX G := by
  rw [map_mul, intHom_apply R hX (C a), map_C, subst_C]
  rfl

omit [CharZero K] [Finite Φ] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
  [FirstCountableTopology K] in
theorem prod_rename_normalised [Finite Φ] {θ : MvPowerSeries Φ K} (a : K) :
    ∏ r : Fin 5, rename (fun τ ↦ (τ, r)) (C a * θ) =
      C (a ^ 5) * ∏ r : Fin 5, rename (fun τ ↦ (τ, r)) θ := by
  simp only [map_mul, rename_C, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← map_pow]

/-- `Cubical.CubicalFrame.exists_diag_five` for a series `θ` whose constant coefficient is a unit
of `R`, the frame being that of the normalised series. -/
theorem CubicalFrame.exists_diag_five_of_unit (hθi : (constantCoeff θ)⁻¹ ∈ R)
    (H : CubicalFrame R (C (constantCoeff θ)⁻¹ * θ) x) (b : Fin 4 → K)
    (hb : ∀ r, b r ∈ natClosure K) (hsq : ∑ r, b r ^ 2 = -1) (g : MvPowerSeries Φ R) :
    ∃ G : MvPowerSeries (Φ × Fin 5) R,
      ((∏ r, rename (fun τ ↦ (τ, r)) θ) *
          intHom R (constantCoeff_copies H.x_zero (Fin 5)) G).subst
          (fun y : Φ × Fin 5 ↦ (![b 0, b 1, b 2, b 3, 1] : Fin 5 → K) y.2 •
            (MvPowerSeries.X y.1 : MvPowerSeries Φ K)) =
        intHom R H.x_zero g := by
  obtain ⟨G₀, hG₀⟩ := H.exists_diag_five b hb hsq g
  refine ⟨C ⟨(constantCoeff θ)⁻¹ ^ 5, pow_mem hθi 5⟩ * G₀, ?_⟩
  rw [intHom_C_mul, ← hG₀, prod_rename_normalised]
  congr 1
  ring

/-- `Cubical.CubicalFrame.exists_poincare_five` for a series `θ` whose constant coefficient is a
unit of `R`, written in the variables `Φ ⊕ Φ`:
`Ψ(c₁ z + c₂ z') · θ(z) θ(z') = θ(0) · θ(z + z')` with `Ψ` in the five-copy power-one module. -/
theorem CubicalFrame.exists_poincare_five_of_unit (hθi : (constantCoeff θ)⁻¹ ∈ R)
    (H : CubicalFrame R (C (constantCoeff θ)⁻¹ * θ) x) (b : Fin 4 → K)
    (hb : ∀ r, b r ∈ natClosure K) (hsq : ∑ r, b r ^ 2 = -1) :
    ∃ G : MvPowerSeries (Φ × Fin 5) R,
      ((∏ r, rename (fun τ ↦ (τ, r)) θ) *
          intHom R (constantCoeff_copies H.x_zero (Fin 5)) G).subst
          (fun y : Φ × Fin 5 ↦
            (![b 0, b 1, b 2, b 3, 1] : Fin 5 → K) y.2 •
              (MvPowerSeries.X (Sum.inl y.1) : MvPowerSeries (Φ ⊕ Φ) K) +
            (![-b 1, b 0, b 3, -b 2, 1] : Fin 5 → K) y.2 •
              (MvPowerSeries.X (Sum.inr y.1) : MvPowerSeries (Φ ⊕ Φ) K)) *
          (rename Sum.inl θ * rename Sum.inr θ) =
        C (constantCoeff θ) *
          θ.subst (fun τ ↦ (MvPowerSeries.X (Sum.inl τ) + MvPowerSeries.X (Sum.inr τ) :
            MvPowerSeries (Φ ⊕ Φ) K)) := by
  have hθ0 : constantCoeff θ ≠ 0 := by
    intro h0
    have h1 := H.theta_one
    rw [map_mul, h0, mul_zero] at h1
    exact zero_ne_one h1
  obtain ⟨G₀, hG₀⟩ := H.exists_poincare_five b hb hsq
  refine ⟨C ⟨(constantCoeff θ)⁻¹ ^ 5, pow_mem hθi 5⟩ * G₀, ?_⟩
  rw [intHom_C_mul]
  rw [prod_rename_normalised] at hG₀
  set F : MvPowerSeries (Φ × Fin 5) K := (∏ r, rename (fun τ ↦ (τ, r)) θ) *
    (C ((⟨(constantCoeff θ)⁻¹ ^ 5, pow_mem hθi 5⟩ : R) : K) *
      intHom R (constantCoeff_copies H.x_zero (Fin 5)) G₀) with hF
  have hF' : C ((constantCoeff θ)⁻¹ ^ 5) * (∏ r : Fin 5, rename (fun τ ↦ (τ, r)) θ) *
      intHom R (constantCoeff_copies H.x_zero (Fin 5)) G₀ = F := by
    rw [hF]
    ring
  rw [hF'] at hG₀
  let e : Φ × Fin 2 → Φ ⊕ Φ := fun s ↦ if s.2 = 0 then Sum.inl s.1 else Sum.inr s.1
  let T₂ : Φ × Fin 5 → MvPowerSeries (Φ × Fin 2) K := fun y ↦
    (![b 0, b 1, b 2, b 3, 1] : Fin 5 → K) y.2 •
      (MvPowerSeries.X (y.1, (0 : Fin 2)) : MvPowerSeries (Φ × Fin 2) K) +
    (![-b 1, b 0, b 3, -b 2, 1] : Fin 5 → K) y.2 •
      (MvPowerSeries.X (y.1, (1 : Fin 2)) : MvPowerSeries (Φ × Fin 2) K)
  have hT₂ : HasSubst T₂ := hasSubst_of_constantCoeff_zero fun y ↦ by simp [T₂]
  have h := congrArg (rename e) hG₀
  rw [map_mul, map_mul, rename_subst e hT₂] at h
  have eT : (fun y ↦ rename e (T₂ y)) = fun y : Φ × Fin 5 ↦
      (![b 0, b 1, b 2, b 3, 1] : Fin 5 → K) y.2 •
        (MvPowerSeries.X (Sum.inl y.1) : MvPowerSeries (Φ ⊕ Φ) K) +
      (![-b 1, b 0, b 3, -b 2, 1] : Fin 5 → K) y.2 •
        (MvPowerSeries.X (Sum.inr y.1) : MvPowerSeries (Φ ⊕ Φ) K) := by
    funext y
    simp [T₂, e]
  have eQ : ∀ v : Fin 2 → K, rename e (Q (C (constantCoeff θ)⁻¹ * θ) v) =
      C (constantCoeff θ)⁻¹ * θ.subst (fun τ ↦ (v 0 • MvPowerSeries.X (Sum.inl τ) +
        v 1 • MvPowerSeries.X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) K)) := by
    intro v
    have hs : HasSubst fun τ : Φ ↦ (v 0 • MvPowerSeries.X (Sum.inl τ) +
        v 1 • MvPowerSeries.X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) K) :=
      hasSubst_of_constantCoeff_zero fun τ ↦ by simp
    rw [Q, rename_subst e (hasSubst_of_constantCoeff_zero (constantCoeff_lin v))]
    have : (fun τ ↦ rename e (lin v τ)) = fun τ : Φ ↦ (v 0 • MvPowerSeries.X (Sum.inl τ) +
        v 1 • MvPowerSeries.X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) K) := by
      funext τ
      simp [lin, Fin.sum_univ_two, e]
    rw [this, subst_mul hs, subst_C]
  have r1 : θ.subst (fun τ ↦ ((![1, 0] : Fin 2 → K) 0 • MvPowerSeries.X (Sum.inl τ) +
      (![1, 0] : Fin 2 → K) 1 • MvPowerSeries.X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) K)) =
      rename Sum.inl θ := by
    rw [rename_eq_subst]
    congr 1
    funext τ
    simp
  have r2 : θ.subst (fun τ ↦ ((![0, 1] : Fin 2 → K) 0 • MvPowerSeries.X (Sum.inl τ) +
      (![0, 1] : Fin 2 → K) 1 • MvPowerSeries.X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) K)) =
      rename Sum.inr θ := by
    rw [rename_eq_subst]
    congr 1
    funext τ
    simp
  have r3 : θ.subst (fun τ ↦ ((![1, 1] : Fin 2 → K) 0 • MvPowerSeries.X (Sum.inl τ) +
      (![1, 1] : Fin 2 → K) 1 • MvPowerSeries.X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) K)) =
      θ.subst (fun τ ↦ (MvPowerSeries.X (Sum.inl τ) + MvPowerSeries.X (Sum.inr τ) :
        MvPowerSeries (Φ ⊕ Φ) K)) := by
    congr 1
    funext τ
    simp
  rw [eT, eQ, eQ, eQ, r1, r2, r3] at h
  have hc : (C (constantCoeff θ) : MvPowerSeries (Φ ⊕ Φ) K) * C (constantCoeff θ)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hθ0, map_one]
  linear_combination (C (constantCoeff θ) : MvPowerSeries (Φ ⊕ Φ) K) ^ 2 * h +
    (-(F.subst (fun y : Φ × Fin 5 ↦
        (![b 0, b 1, b 2, b 3, 1] : Fin 5 → K) y.2 •
          (MvPowerSeries.X (Sum.inl y.1) : MvPowerSeries (Φ ⊕ Φ) K) +
        (![-b 1, b 0, b 3, -b 2, 1] : Fin 5 → K) y.2 •
          (MvPowerSeries.X (Sum.inr y.1) : MvPowerSeries (Φ ⊕ Φ) K)) *
        rename Sum.inl θ * rename Sum.inr θ *
        (1 + C (constantCoeff θ) * C (constantCoeff θ)⁻¹)) +
      C (constantCoeff θ) * θ.subst (fun τ ↦ (MvPowerSeries.X (Sum.inl τ) +
        MvPowerSeries.X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) K))) * hc

end FiveCopy

section Restriction

variable {Φ K : Type*} [Field K]

/-- Killing the variables outside the image of an embedding commutes with substitution. -/
theorem killCompl_subst {σ τ υ : Type*} [Finite σ] (e : υ ↪ τ) {a : σ → MvPowerSeries τ K}
    (ha : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ K) :
    killCompl e (f.subst a) = f.subst (fun s ↦ killCompl e (a s)) := by
  have hb : ∀ s, constantCoeff (killCompl e (a s)) = 0 := fun s ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
      coeff_zero_eq_constantCoeff_apply, ha]
  ext β
  rw [coeff_killCompl, coeff_subst (hasSubst_of_constantCoeff_zero ha),
    coeff_subst (hasSubst_of_constantCoeff_zero hb)]
  refine finsum_congr fun d ↦ ?_
  rw [← coeff_killCompl, map_finsuppProd]
  simp_rw [map_pow]

/-- **The Poincaré series is `1` on the first axis.** If `F(z, z') θ(z) θ(z') = θ(0) θ(z + z')`
then `F(z, 0) = 1`. -/
theorem killCompl_inl_eq_one [Finite Φ] {θ : MvPowerSeries Φ K} (hθ0 : constantCoeff θ ≠ 0)
    {F : MvPowerSeries (Φ ⊕ Φ) K}
    (h : F * (rename Sum.inl θ * rename Sum.inr θ) = C (constantCoeff θ) *
      θ.subst (fun τ ↦ (MvPowerSeries.X (Sum.inl τ) + MvPowerSeries.X (Sum.inr τ) :
        MvPowerSeries (Φ ⊕ Φ) K))) :
    killCompl (⟨Sum.inl, Sum.inl_injective⟩ : Φ ↪ Φ ⊕ Φ) F = 1 := by
  classical
  set e : Φ ↪ Φ ⊕ Φ := ⟨Sum.inl, Sum.inl_injective⟩ with he
  have h1 : killCompl e (rename Sum.inl θ) = θ := killCompl_rename_app (e := e) θ
  have h2 : killCompl e (rename Sum.inr θ) = C (constantCoeff θ) := by
    ext β
    rw [coeff_killCompl]
    by_cases hβ : β = 0
    · subst hβ
      rw [Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply, constantCoeff_rename,
        coeff_zero_eq_constantCoeff_apply, constantCoeff_C]
    · have hx : Finsupp.embDomain e β ∉ Set.range (Finsupp.mapDomain (Sum.inr : Φ → Φ ⊕ Φ)) := by
        rintro ⟨y, hy⟩
        apply hβ
        ext τ
        have := congrArg (fun g : Φ ⊕ Φ →₀ ℕ ↦ g (e τ)) hy
        simp only [Finsupp.embDomain_apply_self] at this
        rw [← this]
        exact Finsupp.mapDomain_of_notMem_range _ _ (by simp [e])
      rw [coeff_rename_eq_zero _ _ hx, coeff_C]
      simp only [hβ, ↓reduceIte]
  have h3 : killCompl e (θ.subst (fun τ ↦ (MvPowerSeries.X (Sum.inl τ) +
      MvPowerSeries.X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) K))) = θ := by
    rw [killCompl_subst e (fun τ ↦ by simp) θ]
    have : (fun τ ↦ killCompl e (MvPowerSeries.X (Sum.inl τ) + MvPowerSeries.X (Sum.inr τ) :
        MvPowerSeries (Φ ⊕ Φ) K)) = (MvPowerSeries.X : Φ → MvPowerSeries Φ K) := by
      funext τ
      rw [map_add, show (Sum.inl τ : Φ ⊕ Φ) = e τ from rfl, killCompl_X,
        killCompl_X_eq_zero (by simp [e]), add_zero]
    rw [this, subst_self]
    rfl
  have h4 := congrArg (killCompl e) h
  rw [map_mul, map_mul, h1, h2, map_mul, killCompl_C, h3] at h4
  have hθ : θ ≠ 0 := fun h0 ↦ hθ0 (by rw [h0, map_zero])
  have hC : (C (constantCoeff θ) : MvPowerSeries Φ K) ≠ 0 := fun h0 ↦ hθ0 (by
    have := congrArg (constantCoeff (σ := Φ) (R := K)) h0
    rwa [constantCoeff_C, map_zero] at this)
  exact mul_right_cancel₀ (mul_ne_zero hθ hC) (by rw [h4, one_mul, mul_comm])

end Restriction

section Padic

variable {p : ℕ} [Fact p.Prime]

/-- `-1` is a limit of natural numbers in `ℂ_[p]`. -/
theorem neg_one_mem_natClosure_padicComplex : (-1 : ℂ_[p]) ∈ natClosure ℂ_[p] := by
  rw [mem_natClosure_iff]
  have hp1 : ‖(p : ℂ_[p])‖ < 1 := New.norm_p_lt_one
  have h : Tendsto (fun n : ℕ ↦ ((p ^ n - 1 : ℕ) : ℂ_[p])) atTop (𝓝 (-1)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (p : ℂ_[p]) ^ n - 1) atTop (𝓝 (0 - 1)) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp1).sub_const 1
    rw [zero_sub] at h0
    refine h0.congr fun n ↦ ?_
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos), Nat.cast_pow, Nat.cast_one]
  exact mem_closure_of_tendsto h (Eventually.of_forall fun n ↦ ⟨_, rfl⟩)

/-- A limit of natural numbers in `ℂ_[p]` has norm at most `1`. -/
theorem norm_le_one_of_mem_natClosure {c : ℂ_[p]} (hc : c ∈ natClosure ℂ_[p]) : ‖c‖ ≤ 1 := by
  have h : closure (Set.range ((↑) : ℕ → ℂ_[p])) ⊆ (New.valRingCp p : Set ℂ_[p]) :=
    closure_minimal (by
      rintro _ ⟨n, rfl⟩
      exact natCast_mem (New.valRingCp p) n) New.valRingCp.isClosed
  exact New.mem_valRingCp.1 (h (mem_natClosure_iff.1 hc))

/-- The ring homomorphism from `ℤ_[p]` to `ℂ_[p]`. -/
noncomputable def padicIntToComplex : ℤ_[p] →+* ℂ_[p] :=
  (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom

theorem continuous_padicIntToComplex : Continuous (padicIntToComplex (p := p)) :=
  (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val

/-- The image of `ℤ_[p]` in `ℂ_[p]` consists of limits of natural numbers. -/
theorem padicIntToComplex_mem_natClosure (a : ℤ_[p]) :
    padicIntToComplex a ∈ natClosure ℂ_[p] := by
  rw [mem_natClosure_iff]
  have ha : a ∈ closure (Set.range ((↑) : ℕ → ℤ_[p])) := PadicInt.denseRange_natCast a
  refine map_mem_closure continuous_padicIntToComplex ha ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨n, (map_natCast _ n).symm⟩

/-- `-1` is a sum of four squares in `ℤ_[p]`: four squares of `p ^ n - 1` and compactness. -/
theorem exists_four_squares_padicInt : ∃ b : Fin 4 → ℤ_[p], ∑ r, b r ^ 2 = -1 := by
  have h := fun n : ℕ ↦ Nat.sum_four_squares (p ^ n - 1)
  choose a b c d habcd using h
  let s : ℕ → Fin 4 → ℤ_[p] := fun n ↦ ![(a n : ℤ_[p]), b n, c n, d n]
  obtain ⟨l, φ, hφ, hl⟩ := CompactSpace.tendsto_subseq s
  refine ⟨l, ?_⟩
  have h1 : Tendsto (fun n ↦ ∑ r, (s (φ n) r) ^ 2) atTop (𝓝 (∑ r, l r ^ 2)) :=
    tendsto_finsetSum _ fun r _ ↦ (((continuous_apply r).tendsto l).comp hl).pow 2
  have h2 : ∀ n, ∑ r, (s (φ n) r) ^ 2 = (p : ℤ_[p]) ^ (φ n) - 1 := by
    intro n
    have h3 := congrArg (Nat.cast : ℕ → ℤ_[p]) (habcd (φ n))
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)] at h3
    push_cast at h3
    rw [← h3]
    simp [s, Fin.sum_univ_four]
  have h4 : Tendsto (fun n ↦ (p : ℤ_[p]) ^ (φ n) - 1) atTop (𝓝 (0 - 1)) :=
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast
        (Fact.out : p.Prime).one_lt))).comp hφ.tendsto_atTop).sub_const 1
  simp_rw [h2] at h1
  rw [zero_sub] at h4
  exact tendsto_nhds_unique h1 h4

/-- `-1` is a sum of four squares of limits of natural numbers in `ℂ_[p]`, for every prime `p`. -/
theorem exists_four_squares_padicComplex :
    ∃ b : Fin 4 → ℂ_[p], (∀ r, b r ∈ natClosure ℂ_[p]) ∧ ∑ r, b r ^ 2 = -1 := by
  obtain ⟨b, hb⟩ := exists_four_squares_padicInt (p := p)
  refine ⟨fun r ↦ padicIntToComplex (b r), fun r ↦ padicIntToComplex_mem_natClosure _, ?_⟩
  have := congrArg (padicIntToComplex (p := p)) hb
  simpa [map_sum] using this

end Padic

end Cubical
