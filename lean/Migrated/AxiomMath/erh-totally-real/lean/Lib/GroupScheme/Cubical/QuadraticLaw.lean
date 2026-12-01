import Lib.GroupScheme.Cubical.IntegralFrame

/-!
# The quadratic law of a cubical frame

A *cubical frame* (`Cubical.CubicalFrame`) is a normalised power series `θ` in Lie variables
together with formal parameters `x` such that, over a closed subring `R` of a topological field
`K`: the parameters of a sum are integral in the parameters of the summands (a formal group), the
cube quotient of `θ` is integral in the parameters of three copies, and `θ(-z)/θ(z)` is integral
in the parameters.  This is what a symmetric rigidified cubical line on a formal group over `R`
gives for a local generator `θ`.

## Main results

* `Cubical.quadratic_of_cube`, `Cubical.quadratic_of_cube_mul`: a function `ℕ × ℕ → G` into a
  commutative group that satisfies the cube relation and is quadratic on `(2, 0)` and `(0, 2)` is
  a quadratic form.
* `Cubical.CubicalFrame.cls_natCast`: modulo units integral in the parameters,
  `θ(a z₀ + b z₁) ≡ θ(z₀)^(a²) θ(z₁)^(b²) (θ(z₀+z₁)/(θ(z₀)θ(z₁)))^(ab)` for natural `a`, `b`.
* `Cubical.CubicalFrame.prod_law`: the same for a finite product of `θ` at linear forms whose
  coefficients are limits of natural numbers (over `ℂ_[p]`: elements of `ℤ_p`), when the three
  sums of products of coefficients are natural numbers. The passage to the limit uses
  `Cubical.tendsto_pow_one` and `Cubical.mem_range_intHom_of_tendsto`.
-/

open MvPowerSeries Filter Topology

open scoped MvPowerSeries.WithPiTopology

namespace Cubical

section Abstract

variable {G : Type*} [AddCommGroup G]

/-- A function of two natural numbers with values in a commutative group that satisfies the
cube relation and is quadratic on the two doubled generators is a quadratic form. -/
theorem quadratic_of_cube (q : ℕ → ℕ → G)
    (hcube : ∀ a b a' b' a'' b'' : ℕ,
      q (a + a' + a'') (b + b' + b'') + q a b + q a' b' + q a'' b'' =
        q (a + a') (b + b') + q (a + a'') (b + b'') + q (a' + a'') (b' + b''))
    (h20 : q 2 0 = (4 : ℤ) • q 1 0) (h02 : q 0 2 = (4 : ℤ) • q 0 1) (a b : ℕ) :
    q a b = ((a : ℤ) ^ 2) • q 1 0 + ((b : ℤ) ^ 2) • q 0 1 +
      ((a : ℤ) * b) • (q 1 1 - q 1 0 - q 0 1) := by
  have h00 : q 0 0 = 0 := by
    have h := hcube 0 0 0 0 0 0
    simp only [add_zero] at h
    simpa using h
  -- the column `a = 0`
  have hcol : ∀ b : ℕ, q 0 b = ((b : ℤ) ^ 2) • q 0 1 := by
    intro b
    induction b using Nat.twoStepInduction with
    | zero => simp [h00]
    | one => simp
    | more b ih0 ih1 =>
      have h := hcube 0 1 0 1 0 b
      simp only [add_zero] at h
      rw [show 1 + 1 + b = b + 2 by ring, show 1 + b = b + 1 by ring, h02, ih0, ih1] at h
      have h' : q 0 (b + 2) = (4 : ℤ) • q 0 1 + ((b + 1 : ℕ) : ℤ) ^ 2 • q 0 1 +
          ((b + 1 : ℕ) : ℤ) ^ 2 • q 0 1 - q 0 1 - q 0 1 - ((b : ℤ) ^ 2) • q 0 1 := by
        rw [← h]
        abel
      rw [h']
      push_cast
      module
  -- the column `a = 1`
  have hcol1 : ∀ b : ℕ, q 1 b = q 1 0 + ((b : ℤ) ^ 2) • q 0 1 +
      (b : ℤ) • (q 1 1 - q 1 0 - q 0 1) := by
    intro b
    induction b using Nat.twoStepInduction with
    | zero => simp
    | one =>
      simp only [Nat.cast_one, one_pow, one_smul]
      abel
    | more b ih0 ih1 =>
      have h := hcube 0 1 0 1 1 b
      simp only [add_zero, zero_add] at h
      rw [show 1 + 1 + b = b + 2 by ring, show 1 + b = b + 1 by ring, h02, ih0, ih1] at h
      linear_combination (norm := (push_cast; module)) h
  -- the general case, by the same recursion in `a`
  induction a using Nat.twoStepInduction with
  | zero =>
    rw [hcol b]
    simp
  | one =>
    rw [hcol1 b]
    simp
  | more a ih0 ih1 =>
    have h := hcube 1 0 1 0 a b
    simp only [add_zero, zero_add] at h
    rw [show 1 + 1 + a = a + 2 by ring, show 1 + a = a + 1 by ring, show (1 : ℕ) + 1 = 2 from rfl,
      h20, ih0, ih1] at h
    linear_combination (norm := (push_cast; module)) h

/-- Multiplicative form of `Cubical.quadratic_of_cube`. -/
theorem quadratic_of_cube_mul {G : Type*} [CommGroup G] (q : ℕ → ℕ → G)
    (hcube : ∀ a b a' b' a'' b'' : ℕ,
      q (a + a' + a'') (b + b' + b'') * q a b * q a' b' * q a'' b'' =
        q (a + a') (b + b') * q (a + a'') (b + b'') * q (a' + a'') (b' + b''))
    (h20 : q 2 0 = q 1 0 ^ 4) (h02 : q 0 2 = q 0 1 ^ 4) (a b : ℕ) :
    q a b = q 1 0 ^ (a ^ 2) * q 0 1 ^ (b ^ 2) * (q 1 1 / q 1 0 / q 0 1) ^ (a * b) := by
  have h := quadratic_of_cube (G := Additive G) (fun a b ↦ Additive.ofMul (q a b))
    (fun a b a' b' a'' b'' ↦ congrArg Additive.ofMul (hcube a b a' b' a'' b''))
    (by
      change Additive.ofMul (q 2 0) = (4 : ℤ) • Additive.ofMul (q 1 0)
      rw [h20, ofMul_pow]
      exact (natCast_zsmul _ 4).symm)
    (by
      change Additive.ofMul (q 0 2) = (4 : ℤ) • Additive.ofMul (q 0 1)
      rw [h02, ofMul_pow]
      exact (natCast_zsmul _ 4).symm) a b
  apply Additive.ofMul.injective
  rw [h, ofMul_mul, ofMul_mul, ofMul_pow, ofMul_pow, ofMul_pow, ofMul_div, ofMul_div,
    ← natCast_zsmul, ← natCast_zsmul, ← natCast_zsmul]
  push_cast
  rfl

end Abstract

section Law

variable {Φ K : Type*} [Field K] [Finite Φ]
  [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] [FirstCountableTopology K]

/-- The limits of natural numbers in `K`: the closure of the image of `ℕ`, a subsemiring. Over
`ℂ_[p]` it is the image of `ℤ_p`. -/
def natClosure (K : Type*) [Semiring K] [TopologicalSpace K] [IsTopologicalSemiring K] :
    Subsemiring K :=
  (Nat.castRingHom K).rangeS.topologicalClosure

omit [T2Space K] [FirstCountableTopology K] in
theorem mem_natClosure_iff {c : K} :
    c ∈ natClosure K ↔ c ∈ closure (Set.range ((↑) : ℕ → K)) := by
  rw [natClosure, ← SetLike.mem_coe, Subsemiring.topologicalClosure_coe]
  rfl

omit [T2Space K] [FirstCountableTopology K] in
theorem natCast_mem_natClosure (n : ℕ) : (n : K) ∈ natClosure K :=
  natCast_mem _ n

/-- **Cubical frame.** A normalised series `θ` (constant coefficient `1`) in the variables `Φ`
and formal parameters `x` (series without constant term, with a two-sided inverse `y`) such that, over the closed
subring `R`:

* `group`: the parameters of a sum are integral in the parameters of the summands;
* `cube`: the cube quotient
  `θ(z₀+z₁+z₂) θ(z₀) θ(z₁) θ(z₂) / (θ(z₀+z₁) θ(z₀+z₂) θ(z₁+z₂))` is integral in the parameters of
  the three copies (`lin ![1, 1, 0] τ` is the variable `z₀ + z₁` in the coordinate `τ`, and so
  on);
* `symm`: `θ(-z) / θ(z)` is integral in the parameters.

On a formal group with a rigidified symmetric cubical line these are the integrality of the
group law, of the cubical structure and of the symmetry, written with a local generator `θ`. -/
structure CubicalFrame (R : Subring K) (θ : MvPowerSeries Φ K) (x : Φ → MvPowerSeries Φ K) :
    Prop where
  theta_one : constantCoeff θ = 1
  x_zero : ∀ τ, constantCoeff (x τ) = 0
  inverse : ∃ y : Φ → MvPowerSeries Φ K, (∀ τ, constantCoeff (y τ) = 0) ∧
    (∀ τ, (x τ).subst y = MvPowerSeries.X τ) ∧ ∀ τ, (y τ).subst x = MvPowerSeries.X τ
  group : ∀ τ, (x τ).subst
      (fun τ' ↦ MvPowerSeries.X (τ', (0 : Fin 2)) + MvPowerSeries.X (τ', 1)) ∈
    (intHom R (constantCoeff_copies x_zero (Fin 2))).range
  cube : ∃ u ∈ (intHom R (constantCoeff_copies x_zero (Fin 3))).range,
    θ.subst (lin (![1, 1, 1] : Fin 3 → K)) * θ.subst (lin (![1, 0, 0] : Fin 3 → K)) *
        θ.subst (lin (![0, 1, 0] : Fin 3 → K)) * θ.subst (lin (![0, 0, 1] : Fin 3 → K)) =
      θ.subst (lin (![1, 1, 0] : Fin 3 → K)) * θ.subst (lin (![1, 0, 1] : Fin 3 → K)) *
        θ.subst (lin (![0, 1, 1] : Fin 3 → K)) * u
  symm : ∃ s ∈ (intHom R x_zero).range, θ.subst (fun τ ↦ (-1 : K) • MvPowerSeries.X τ) = θ * s
  closed : IsClosed (R : Set K)
  neg_one : (-1 : K) ∈ natClosure K

variable {κ : Type*} [Fintype κ]

/-- The series `θ(∑ r, c r • z_r)` on `κ` copies. -/
noncomputable def Q (θ : MvPowerSeries Φ K) (c : κ → K) : MvPowerSeries (Φ × κ) K :=
  θ.subst (lin c)

omit [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
  [FirstCountableTopology K] in
theorem constantCoeff_Q {θ : MvPowerSeries Φ K} (hθ : constantCoeff θ = 1) (c : κ → K) :
    constantCoeff (Q θ c) = 1 := by
  rw [Q, constantCoeff_subst_of_zero (constantCoeff_lin c), hθ]

omit [Finite Φ] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
  [FirstCountableTopology K] in
theorem Q_zero {θ : MvPowerSeries Φ K} (hθ : constantCoeff θ = 1) :
    Q θ (0 : κ → K) = 1 := by
  have : lin (Φ := Φ) (0 : κ → K) = 0 := by
    funext τ
    simp [lin]
  rw [Q, this, subst_zero_eq_C_constantCoeff, hθ]
  simp

variable {R : Subring K} {θ : MvPowerSeries Φ K} {x : Φ → MvPowerSeries Φ K}

/-- The cube relation pulled back along a linear substitution with rows `a₀`, `a₁`, `a₂`. -/
theorem CubicalFrame.cube_lin (H : CubicalFrame R θ x) (a₀ a₁ a₂ : κ → K)
    (h₀ : ∀ r, a₀ r ∈ natClosure K) (h₁ : ∀ r, a₁ r ∈ natClosure K)
    (h₂ : ∀ r, a₂ r ∈ natClosure K) :
    ∃ w ∈ (intHom R (constantCoeff_copies H.x_zero κ)).range,
      Q θ (a₀ + a₁ + a₂) * Q θ a₀ * Q θ a₁ * Q θ a₂ =
        Q θ (a₀ + a₁) * Q θ (a₀ + a₂) * Q θ (a₁ + a₂) * w := by
  obtain ⟨y, hy, hxy, -⟩ := H.inverse
  obtain ⟨u, hu, hcube⟩ := H.cube
  let c : Fin 3 → κ → K := ![a₀, a₁, a₂]
  have hc : ∀ r' r, c r' r ∈ closure (Set.range ((↑) : ℕ → K)) := by
    intro r' r
    fin_cases r'
    · exact mem_natClosure_iff.1 (h₀ r)
    · exact mem_natClosure_iff.1 (h₁ r)
    · exact mem_natClosure_iff.1 (h₂ r)
  have hs : HasSubst (linMap (Φ := Φ) c) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_linMap c)
  refine ⟨u.subst (linMap c), subst_mem_range_intHom R _ _ (constantCoeff_linMap c)
    (copies_subst_linMap_mem R H.x_zero H.closed H.group hy hxy c hc) hu, ?_⟩
  have h := congrArg (subst (linMap (Φ := Φ) c)) hcube
  simp only [subst_mul hs, subst_lin_subst_linMap] at h
  have e : ∀ v : Fin 3 → K, (fun r ↦ ∑ r' : Fin 3, v r' * c r' r) =
      v 0 • a₀ + v 1 • a₁ + v 2 • a₂ := by
    intro v
    funext r
    simp [Fin.sum_univ_three, c]
  simp only [e] at h
  simpa [Q] using h

omit [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
  [FirstCountableTopology K] [Fintype κ] in
/-- Two units with constant coefficient `1` whose quotient is integral in a frame are congruent
modulo the integral units. -/
theorem mem_intUnits_of_eq [Finite κ] {X : Φ × κ → MvPowerSeries (Φ × κ) K}
    (hX : ∀ s, constantCoeff (X s) = 0) {A B : (MvPowerSeries (Φ × κ) K)ˣ}
    (hA : constantCoeff (A : MvPowerSeries (Φ × κ) K) = 1)
    (hB : constantCoeff (B : MvPowerSeries (Φ × κ) K) = 1) {w : MvPowerSeries (Φ × κ) K}
    (hw : w ∈ (intHom R hX).range) (h : (A : MvPowerSeries (Φ × κ) K) = B * w) :
    B⁻¹ * A ∈ IntUnits R hX := by
  have hcoe : ((B⁻¹ * A : (MvPowerSeries (Φ × κ) K)ˣ) : MvPowerSeries (Φ × κ) K) = w := by
    rw [Units.val_mul, h, ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨?_, hcoe ▸ hw⟩
  rw [hcoe]
  have h1 := congrArg (constantCoeff (σ := Φ × κ) (R := K)) h
  rw [map_mul, hA, hB, one_mul] at h1
  exact h1.symm

/-- The unit `θ(∑ r, c r • z_r)`. -/
noncomputable def Qu (hθ : constantCoeff θ = 1) (c : κ → K) : (MvPowerSeries (Φ × κ) K)ˣ :=
  (isUnit_iff_constantCoeff.2 (by rw [constantCoeff_Q hθ c]; exact isUnit_one)).unit

omit [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
  [FirstCountableTopology K] in
@[simp]
theorem coe_Qu (hθ : constantCoeff θ = 1) (c : κ → K) :
    (Qu hθ c : MvPowerSeries (Φ × κ) K) = Q θ c :=
  IsUnit.unit_spec _

omit [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
  [FirstCountableTopology K] in
theorem Qu_zero (hθ : constantCoeff θ = 1) : Qu hθ (0 : κ → K) = 1 :=
  Units.ext (by rw [coe_Qu, Q_zero hθ, Units.val_one])

/-- The class of `θ(∑ r, c r • z_r)` modulo the units that are integral in the parameters. -/
noncomputable def CubicalFrame.cls (H : CubicalFrame R θ x) (c : κ → K) :
    (MvPowerSeries (Φ × κ) K)ˣ ⧸ IntUnits R (constantCoeff_copies H.x_zero κ) :=
  QuotientGroup.mk (Qu H.theta_one c)

omit [T2Space K] [FirstCountableTopology K] in
theorem CubicalFrame.cls_zero (H : CubicalFrame R θ x) : H.cls (0 : κ → K) = 1 := by
  rw [CubicalFrame.cls, Qu_zero]
  rfl

/-- The cube relation for the classes. -/
theorem CubicalFrame.cube_cls (H : CubicalFrame R θ x) (a₀ a₁ a₂ : κ → K)
    (h₀ : ∀ r, a₀ r ∈ natClosure K) (h₁ : ∀ r, a₁ r ∈ natClosure K)
    (h₂ : ∀ r, a₂ r ∈ natClosure K) :
    H.cls (a₀ + a₁ + a₂) * H.cls a₀ * H.cls a₁ * H.cls a₂ =
      H.cls (a₀ + a₁) * H.cls (a₀ + a₂) * H.cls (a₁ + a₂) := by
  obtain ⟨w, hw, h⟩ := H.cube_lin a₀ a₁ a₂ h₀ h₁ h₂
  have hθ := H.theta_one
  have := mem_intUnits_of_eq (constantCoeff_copies H.x_zero κ)
    (A := Qu hθ (a₀ + a₁ + a₂) * Qu hθ a₀ * Qu hθ a₁ * Qu hθ a₂)
    (B := Qu hθ (a₀ + a₁) * Qu hθ (a₀ + a₂) * Qu hθ (a₁ + a₂))
    (by simp [constantCoeff_Q hθ]) (by simp [constantCoeff_Q hθ]) hw (by simpa using h)
  exact (QuotientGroup.eq.2 this).symm

/-- Symmetry for the classes. -/
theorem CubicalFrame.cls_neg (H : CubicalFrame R θ x) (e : κ → K)
    (he : ∀ r, e r ∈ natClosure K) : H.cls (-e) = H.cls e := by
  obtain ⟨y, hy, hxy, -⟩ := H.inverse
  obtain ⟨s, hs, hsym⟩ := H.symm
  have hθ := H.theta_one
  have hsl : HasSubst (lin (Φ := Φ) e) := hasSubst_of_constantCoeff_zero (constantCoeff_lin e)
  have hneg : HasSubst fun τ : Φ ↦ ((-1 : K) • MvPowerSeries.X τ : MvPowerSeries Φ K) :=
    hasSubst_of_constantCoeff_zero fun τ ↦ by simp
  have h := congrArg (subst (lin (Φ := Φ) e)) hsym
  rw [subst_comp_subst_apply hneg hsl, subst_mul hsl] at h
  have h1 : (fun τ : Φ ↦ ((-1 : K) • MvPowerSeries.X τ : MvPowerSeries Φ K).subst (lin e)) =
      lin (-e) := by
    funext τ
    rw [← coe_substAlgHom hsl, map_smul, coe_substAlgHom hsl, subst_X hsl]
    simp [lin, Finset.smul_sum]
  rw [h1] at h
  have hmem : s.subst (lin e) ∈ (intHom R (constantCoeff_copies H.x_zero κ)).range :=
    subst_mem_range_intHom R _ H.x_zero (constantCoeff_lin e)
      (fun τ ↦ subst_lin_mem R H.x_zero H.closed H.group hy hxy e
        (fun r ↦ mem_natClosure_iff.1 (he r)) τ) hs
  have := mem_intUnits_of_eq (constantCoeff_copies H.x_zero κ) (A := Qu hθ (-e)) (B := Qu hθ e)
    (by simp [constantCoeff_Q hθ]) (by simp [constantCoeff_Q hθ]) hmem (by simpa [Q] using h)
  exact (QuotientGroup.eq.2 this).symm

/-- The class of a doubled vector is the fourth power. -/
theorem CubicalFrame.cls_add_self (H : CubicalFrame R θ x) (e : κ → K)
    (he : ∀ r, e r ∈ natClosure K) : H.cls (e + e) = H.cls e ^ 4 := by
  have hne : ∀ r, (-e) r ∈ natClosure K := fun r ↦ by
    have := mul_mem H.neg_one (he r)
    simpa using this
  have h := H.cube_cls e e (-e) he he hne
  rw [H.cls_neg e he] at h
  simp only [add_neg_cancel_right, add_neg_cancel, H.cls_zero, mul_one] at h
  rw [← h]
  simp only [pow_succ, pow_zero, one_mul]

omit [T2Space K] [FirstCountableTopology K] in
theorem vec2_mem_natClosure {u v : K} (hu : u ∈ natClosure K) (hv : v ∈ natClosure K) (r : Fin 2) :
    (![u, v] : Fin 2 → K) r ∈ natClosure K := by
  fin_cases r
  · exact hu
  · exact hv

/-- **The quadratic law for natural coefficients.** Modulo units integral in the parameters,
`θ(a z₀ + b z₁) ≡ θ(z₀)^(a²) θ(z₁)^(b²) (θ(z₀+z₁)/(θ(z₀)θ(z₁)))^(ab)`. -/
theorem CubicalFrame.cls_natCast (H : CubicalFrame R θ x) (a b : ℕ) :
    H.cls (![(a : K), (b : K)] : Fin 2 → K) =
      H.cls (![1, 0] : Fin 2 → K) ^ (a ^ 2) * H.cls (![0, 1] : Fin 2 → K) ^ (b ^ 2) *
        (H.cls (![1, 1] : Fin 2 → K) / H.cls (![1, 0] : Fin 2 → K) /
          H.cls (![0, 1] : Fin 2 → K)) ^ (a * b) := by
  have hv : ∀ u v u' v' : K, (![u, v] : Fin 2 → K) + ![u', v'] = ![u + u', v + v'] := by
    intro u v u' v'
    ext i
    fin_cases i <;> simp
  have hmem : ∀ (a b : ℕ) (r : Fin 2), (![(a : K), (b : K)] : Fin 2 → K) r ∈ natClosure K :=
    fun a b ↦ vec2_mem_natClosure (natCast_mem_natClosure a) (natCast_mem_natClosure b)
  have h := quadratic_of_cube_mul (fun a b : ℕ ↦ H.cls (![(a : K), (b : K)] : Fin 2 → K))
    (fun a b a' b' a'' b'' ↦ by
      have h := H.cube_cls _ _ _ (hmem a b) (hmem a' b') (hmem a'' b'')
      simp only [hv] at h
      push_cast
      exact h)
    (by
      have h := H.cls_add_self _ (hmem 1 0)
      simp only [hv] at h
      norm_num at h ⊢
      exact h)
    (by
      have h := H.cls_add_self _ (hmem 0 1)
      simp only [hv] at h
      norm_num at h ⊢
      exact h) a b
  simpa using h

/-- **The Poincaré quotient is multiplicative in the second variable, up to an integral unit**:
`θ(z₀ + n z₁) = P(z₀, z₁)^n · θ(z₀) · θ(n z₁) · w` with `P = θ(z₀+z₁)/(θ(z₀)θ(z₁))` and `w` a unit
integral in the parameters of the two copies; that is, `P(z₀, n z₁) = P(z₀, z₁)^n · w`. -/
theorem CubicalFrame.poincare_natCast (H : CubicalFrame R θ x) (n : ℕ) :
    ∃ w ∈ IntUnits R (constantCoeff_copies H.x_zero (Fin 2)),
      Qu H.theta_one (![1, (n : K)] : Fin 2 → K) =
        (Qu H.theta_one (![1, 1] : Fin 2 → K) / Qu H.theta_one (![1, 0] : Fin 2 → K) /
            Qu H.theta_one (![0, 1] : Fin 2 → K)) ^ n *
          Qu H.theta_one (![1, 0] : Fin 2 → K) * Qu H.theta_one (![0, (n : K)] : Fin 2 → K) * w := by
  have h1 := H.cls_natCast 1 n
  have h0 := H.cls_natCast 0 n
  simp only [Nat.cast_one, Nat.cast_zero, one_pow, pow_one, one_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, pow_zero, zero_mul] at h1 h0
  have hcls : H.cls (![1, (n : K)] : Fin 2 → K) =
      (H.cls (![1, 1] : Fin 2 → K) / H.cls (![1, 0] : Fin 2 → K) /
          H.cls (![0, 1] : Fin 2 → K)) ^ n *
        H.cls (![1, 0] : Fin 2 → K) * H.cls (![0, (n : K)] : Fin 2 → K) := by
    rw [h1, h0, mul_one]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  refine ⟨((Qu H.theta_one (![1, 1] : Fin 2 → K) / Qu H.theta_one (![1, 0] : Fin 2 → K) /
      Qu H.theta_one (![0, 1] : Fin 2 → K)) ^ n * Qu H.theta_one (![1, 0] : Fin 2 → K) *
      Qu H.theta_one (![0, (n : K)] : Fin 2 → K))⁻¹ * Qu H.theta_one (![1, (n : K)] : Fin 2 → K),
    QuotientGroup.eq.1 hcls.symm, (mul_inv_cancel_left _ _).symm⟩

omit [Finite Φ] [T2Space K] [FirstCountableTopology K] in
/-- Natural numbers converging to a natural number: both truncated differences tend to `0`. -/
theorem tendsto_natCast_tsub {N : ℕ → ℕ} {A : ℕ}
    (hN : Tendsto (fun n ↦ (N n : K)) atTop (𝓝 (A : K))) :
    Tendsto (fun n ↦ ((N n - A : ℕ) : K)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((A - N n : ℕ) : K)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n ↦ (N n : K) - A) atTop (𝓝 0) := by
    simpa using hN.sub_const (A : K)
  have h0' : Tendsto (fun n ↦ (A : K) - N n) atTop (𝓝 0) := by
    simpa using h0.neg
  constructor
  · have : (fun n ↦ ((N n - A : ℕ) : K)) = fun n ↦ if A ≤ N n then (N n : K) - A else 0 := by
      funext n
      split_ifs with h
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
    rw [this]
    exact Tendsto.if' h0 tendsto_const_nhds
  · have : (fun n ↦ ((A - N n : ℕ) : K)) = fun n ↦ if N n ≤ A then (A : K) - N n else 0 := by
      funext n
      split_ifs with h
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
    rw [this]
    exact Tendsto.if' h0' tendsto_const_nhds

variable [CharZero K]

omit [Finite Φ] [T2Space K] [FirstCountableTopology K] in
/-- Powers of a unit with constant coefficient `1` depend continuously on the exponent, for the
topology on the exponents induced from `K`. -/
theorem tendsto_unit_pow {σ : Type*} (u : (MvPowerSeries σ K)ˣ)
    (hu : constantCoeff (u : MvPowerSeries σ K) = 1) {N : ℕ → ℕ} {A : ℕ}
    (hN : Tendsto (fun n ↦ (N n : K)) atTop (𝓝 (A : K))) :
    Tendsto (fun n ↦ ((u ^ N n : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K)) atTop
      (𝓝 ((u ^ A : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K)) := by
  have hu' : constantCoeff ((u⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) = 1 := by
    have := congrArg (constantCoeff (σ := σ) (R := K)) u.mul_inv
    rw [map_mul, hu, one_mul, map_one] at this
    exact this
  obtain ⟨h1, h2⟩ := tendsto_natCast_tsub hN
  have key : ∀ n, ((u ^ N n : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) =
      ((u ^ A : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) * (u : MvPowerSeries σ K) ^ (N n - A) *
        ((u⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) ^ (A - N n) := by
    intro n
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul]
    congr 1
    rcases le_total A (N n) with h | h
    · rw [Nat.sub_eq_zero_of_le h, pow_zero, mul_one, ← pow_add, Nat.add_sub_cancel' h]
    · rw [Nat.sub_eq_zero_of_le h, pow_zero, mul_one, inv_pow, ← div_eq_mul_inv,
        eq_div_iff_mul_eq', ← pow_add, Nat.add_sub_cancel' h]
  simp_rw [key]
  have := ((tendsto_const_nhds (x := ((u ^ A : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K))).mul
    (tendsto_pow_one hu h1)).mul (tendsto_pow_one hu' h2)
  simpa using this

/-- **The quadratic law.** For a finite family of linear forms `c r 0 • z₀ + c r 1 • z₁` whose
coefficients are limits of natural numbers, with `∑ (c r 0)² = A`, `∑ (c r 1)² = B`,
`∑ c r 0 * c r 1 = C` natural numbers:
`∏ r, θ(c r 0 z₀ + c r 1 z₁) = θ(z₀)^A θ(z₁)^B (θ(z₀+z₁)/(θ(z₀)θ(z₁)))^C · w` with `w` a unit
integral in the parameters of the two copies. -/
theorem CubicalFrame.prod_law (H : CubicalFrame R θ x) {ρ : Type*} [Fintype ρ]
    (c : ρ → Fin 2 → K) (hc : ∀ r i, c r i ∈ natClosure K) (A B C : ℕ)
    (hA : ∑ r, c r 0 ^ 2 = A) (hB : ∑ r, c r 1 ^ 2 = B) (hC : ∑ r, c r 0 * c r 1 = C) :
    ∃ w ∈ IntUnits R (constantCoeff_copies H.x_zero (Fin 2)),
      ∏ r, Qu H.theta_one (c r) =
        Qu H.theta_one (![1, 0] : Fin 2 → K) ^ A * Qu H.theta_one (![0, 1] : Fin 2 → K) ^ B *
          (Qu H.theta_one (![1, 1] : Fin 2 → K) / Qu H.theta_one (![1, 0] : Fin 2 → K) /
            Qu H.theta_one (![0, 1] : Fin 2 → K)) ^ C * w := by
  classical
  obtain ⟨y, hy, hxy, -⟩ := H.inverse
  have hθ := H.theta_one
  set U₁ := Qu hθ (![1, 0] : Fin 2 → K) with hU₁
  set U₂ := Qu hθ (![0, 1] : Fin 2 → K) with hU₂
  set U₃ := Qu hθ (![1, 1] : Fin 2 → K) / U₁ / U₂ with hU₃
  -- natural approximations of the coefficients
  have h := fun r i ↦ mem_closure_iff_seq_limit.1 (mem_natClosure_iff.1 (hc r i))
  choose u hu hlim using h
  choose v hv using hu
  have hlim' : ∀ r i, Tendsto (fun n ↦ (v r i n : K)) atTop (𝓝 (c r i)) := fun r i ↦ by
    simp_rw [hv]
    exact hlim r i
  let W : ℕ → (MvPowerSeries (Φ × Fin 2) K)ˣ := fun n ↦
    (U₁ ^ (∑ r, v r 0 n ^ 2) * U₂ ^ (∑ r, v r 1 n ^ 2) * U₃ ^ (∑ r, v r 0 n * v r 1 n))⁻¹ *
      ∏ r, Qu hθ (![(v r 0 n : K), (v r 1 n : K)] : Fin 2 → K)
  -- each approximation is an integral unit
  have hW : ∀ n, W n ∈ IntUnits R (constantCoeff_copies H.x_zero (Fin 2)) := by
    intro n
    rw [← QuotientGroup.eq_one_iff]
    have h1 : ∀ r, ((Qu hθ (![(v r 0 n : K), (v r 1 n : K)] : Fin 2 → K) :
          (MvPowerSeries (Φ × Fin 2) K)ˣ) :
          (MvPowerSeries (Φ × Fin 2) K)ˣ ⧸ IntUnits R (constantCoeff_copies H.x_zero (Fin 2))) =
        (U₁ : (MvPowerSeries (Φ × Fin 2) K)ˣ ⧸ _) ^ (v r 0 n ^ 2) *
          (U₂ : (MvPowerSeries (Φ × Fin 2) K)ˣ ⧸ _) ^ (v r 1 n ^ 2) *
          (U₃ : (MvPowerSeries (Φ × Fin 2) K)ˣ ⧸ _) ^ (v r 0 n * v r 1 n) :=
      fun r ↦ H.cls_natCast (v r 0 n) (v r 1 n)
    simp only [W, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow,
      QuotientGroup.mk_prod, h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    exact inv_mul_cancel _
  -- the limit
  let Wlim : (MvPowerSeries (Φ × Fin 2) K)ˣ :=
    (U₁ ^ A * U₂ ^ B * U₃ ^ C)⁻¹ * ∏ r, Qu hθ (c r)
  have h1U₁ : constantCoeff ((U₁⁻¹ : (MvPowerSeries (Φ × Fin 2) K)ˣ) :
      MvPowerSeries (Φ × Fin 2) K) = 1 := by
    have := congrArg (constantCoeff (σ := Φ × Fin 2) (R := K)) U₁.mul_inv
    rw [map_mul, hU₁, coe_Qu, constantCoeff_Q hθ, one_mul, map_one] at this
    exact this
  have h1U₂ : constantCoeff ((U₂⁻¹ : (MvPowerSeries (Φ × Fin 2) K)ˣ) :
      MvPowerSeries (Φ × Fin 2) K) = 1 := by
    have := congrArg (constantCoeff (σ := Φ × Fin 2) (R := K)) U₂.mul_inv
    rw [map_mul, hU₂, coe_Qu, constantCoeff_Q hθ, one_mul, map_one] at this
    exact this
  have h1U₃ : constantCoeff ((U₃⁻¹ : (MvPowerSeries (Φ × Fin 2) K)ˣ) :
      MvPowerSeries (Φ × Fin 2) K) = 1 := by
    have e : U₃⁻¹ = U₁ * U₂ * (Qu hθ (![1, 1] : Fin 2 → K))⁻¹ := by
      rw [hU₃, div_div, inv_div, div_eq_mul_inv]
    have h3 : constantCoeff (((Qu hθ (![1, 1] : Fin 2 → K))⁻¹ : (MvPowerSeries (Φ × Fin 2) K)ˣ) :
        MvPowerSeries (Φ × Fin 2) K) = 1 := by
      have := congrArg (constantCoeff (σ := Φ × Fin 2) (R := K))
        (Qu hθ (![1, 1] : Fin 2 → K)).mul_inv
      rw [map_mul, coe_Qu, constantCoeff_Q hθ, one_mul, map_one] at this
      exact this
    rw [e, Units.val_mul, Units.val_mul, map_mul, map_mul, h3, hU₁, hU₂, coe_Qu, coe_Qu,
      constantCoeff_Q hθ, constantCoeff_Q hθ, mul_one, mul_one]
  have hsumA : Tendsto (fun n ↦ ((∑ r, v r 0 n ^ 2 : ℕ) : K)) atTop (𝓝 (A : K)) := by
    rw [← hA]
    push_cast
    exact tendsto_finsetSum _ fun r _ ↦ (hlim' r 0).pow 2
  have hsumB : Tendsto (fun n ↦ ((∑ r, v r 1 n ^ 2 : ℕ) : K)) atTop (𝓝 (B : K)) := by
    rw [← hB]
    push_cast
    exact tendsto_finsetSum _ fun r _ ↦ (hlim' r 1).pow 2
  have hsumC : Tendsto (fun n ↦ ((∑ r, v r 0 n * v r 1 n : ℕ) : K)) atTop (𝓝 (C : K)) := by
    rw [← hC]
    push_cast
    exact tendsto_finsetSum _ fun r _ ↦ (hlim' r 0).mul (hlim' r 1)
  have hWn : ∀ n, W n = (U₁⁻¹) ^ (∑ r, v r 0 n ^ 2) * (U₂⁻¹) ^ (∑ r, v r 1 n ^ 2) *
      (U₃⁻¹) ^ (∑ r, v r 0 n * v r 1 n) *
      ∏ r, Qu hθ (![(v r 0 n : K), (v r 1 n : K)] : Fin 2 → K) := by
    intro n
    simp only [W, mul_inv, inv_pow]
  have hWlim : Wlim = (U₁⁻¹) ^ A * (U₂⁻¹) ^ B * (U₃⁻¹) ^ C * ∏ r, Qu hθ (c r) := by
    simp only [Wlim, mul_inv, inv_pow]
  have hQ : ∀ r, Tendsto (fun n ↦ Q θ (![(v r 0 n : K), (v r 1 n : K)] : Fin 2 → K)) atTop
      (𝓝 (Q θ (c r))) := by
    intro r
    refine tendsto_subst (fun _ ↦ constantCoeff_lin _) (constantCoeff_lin _) tendsto_const_nhds
      fun τ ↦ ?_
    refine tendsto_finsetSum _ fun i _ ↦ Tendsto.smul_const ?_ _
    fin_cases i
    · exact hlim' r 0
    · exact hlim' r 1
  have htend : Tendsto (fun n ↦ ((W n : (MvPowerSeries (Φ × Fin 2) K)ˣ) :
      MvPowerSeries (Φ × Fin 2) K)) atTop (𝓝 (Wlim : MvPowerSeries (Φ × Fin 2) K)) := by
    simp_rw [hWn]
    rw [hWlim]
    simp only [Units.val_mul, Units.coe_prod, coe_Qu]
    exact (((tendsto_unit_pow _ h1U₁ hsumA).mul (tendsto_unit_pow _ h1U₂ hsumB)).mul
      (tendsto_unit_pow _ h1U₃ hsumC)).mul (tendsto_finsetProd _ fun r _ ↦ hQ r)
  have hmem : (Wlim : MvPowerSeries (Φ × Fin 2) K) ∈
      (intHom R (constantCoeff_copies H.x_zero (Fin 2))).range :=
    mem_range_intHom_of_tendsto R _ H.closed (constantCoeff_copies hy (Fin 2))
      (copies_subst_copies hy hxy) (fun n ↦ (hW n).2) htend
  have hone : constantCoeff (Wlim : MvPowerSeries (Φ × Fin 2) K) = 1 := by
    rw [hWlim]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_prod, coe_Qu, map_mul, map_pow,
      map_prod, h1U₁, h1U₂, h1U₃, constantCoeff_Q hθ, one_pow, Finset.prod_const_one, mul_one]
  refine ⟨Wlim, ⟨hone, hmem⟩, ?_⟩
  simp only [Wlim]
  rw [mul_inv_cancel_left]

end Law

end Cubical
