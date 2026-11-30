import Lib.CM.Colmez.PELPolarization

/-!
# The Hodge structure `h'` and the trace condition of the quaternionic PEL datum (Yuan–Zhang §3.1)

Source: X. Yuan and S. Zhang, *On the averaged Colmez conjecture* (arXiv:1507.06903v3), §3.1:
"The composition of `h'` and the action of `G'(ℝ)` on `V'_ℝ` induce a Hodge structure on `V'` of
weights `(−1, 0)` and `(0, −1)`", and condition (2): the action of `ℓ ∈ B'` on the Lie algebra has
trace `t (tr_{B'/E} ℓ)`, `t` the trace of `Φ₁ + Φ₂`.

**The split place.** `G'` acts on `V'` on the right, so `h(u)` acts by right multiplication by
`h(u)⁻¹`. For `z ∈ ℂ ∖ ℝ`:

* `hodgeAction z u = Re u + Im u · N_z` is that right multiplier (for `z = i` it is
  `[[x, y], [−y, x]]`, `u = x + y i`, as in the source). `hodgeAction_mul`, `hodgeAction_one`:
  a homomorphism of `ℂ^×`; `hodgeAction_I`: the complex structure `N_z`; `hodgeAction_det`:
  `det = |u|²`; `mul_hodgeAction_eq`: `g · hodgeAction z u = hodgeAction (g z) u · g`.
* `hodgeColumn_mul_hodgeAction`: on the part of the row `(1, −z)` it is multiplication by `u`, on
  the part of the row `(1, −z̄)` by `ū`: the Hodge structure has the two types `(−1, 0)`, `(0, −1)`.
* `psiSplit_mul_hodgeAction`: `ψ (m h, m' h) = |u|² ψ (m, m')` — `h'` lands in the similitudes.
* **The trace condition at the split place.** `lieCoord z : M₂(ℂ) → ℂ² × ℂ²` is a bijection
  (`lieCoord_injective`, `lieCoord_surjective`), additive, which carries the complex structure
  `N_z` to `i` (`lieCoord_mul_hodgeMatrix`) and left multiplication by `ℓ` to `(ℓ, \bar ℓ)`
  (`lieCoord_mul_left`); the trace of the latter is `tr ℓ + \overline{tr ℓ}` (`trace_lie_split`).

**A definite place.** The complex structure is the scalar `i`; `colCoord : M₂(ℂ) → ℂ² × ℂ²` (the
two columns) carries left multiplication by `ℓ` to `(ℓ, ℓ)`, of trace `2 tr ℓ` (`trace_lie_def`).

So `tr (ℓ | Lie) = Σ_{σ ≠ τ} 2 φ_σ (tr ℓ) + (τ₁ + τ₂)(tr ℓ)`, which is `(Φ₁ + Φ₂)(tr_{B'/E} ℓ)`.
-/

noncomputable section

namespace New.Colmez.PELHodge

open Matrix Complex

/-- The right multiplier of `h(u)` on `V'_τ`: `Re u + Im u · N_z`. -/
def hodgeAction (z u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (u.re : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (u.im : ℂ) • hodgeMatrix z

theorem hodgeAction_one (z : ℂ) : hodgeAction z 1 = 1 := by simp [hodgeAction]

theorem hodgeAction_I (z : ℂ) : hodgeAction z Complex.I = hodgeMatrix z := by simp [hodgeAction]

/-- `u ↦ hodgeAction z u` is multiplicative. -/
theorem hodgeAction_mul {z : ℂ} (hz : z.im ≠ 0) (u u' : ℂ) :
    hodgeAction z (u * u') = hodgeAction z u * hodgeAction z u' := by
  simp only [hodgeAction, Complex.mul_re, Complex.mul_im, add_mul, mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hodgeMatrix_mul_self hz]
  push_cast
  module

/-- `hodgeAction z u` is a real matrix. -/
lemma hodgeAction_map_conj (z u : ℂ) :
    (hodgeAction z u).map (starRingEnd ℂ) = hodgeAction z u := by
  have h := hodgeMatrix_map_conj z
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.map_apply] at hij
  simp only [hodgeAction, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    map_add, map_mul, Complex.conj_ofReal, hij]
  have h1 : starRingEnd ℂ ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
    by_cases hd : i = j
    · subst hd; simp
    · simp [hd]
  rw [h1]

/-- `det (hodgeAction z u) = |u|²`. -/
theorem hodgeAction_det {z : ℂ} (hz : z.im ≠ 0) (u : ℂ) :
    (hodgeAction z u).det = (Complex.normSq u : ℝ) := by
  have hz' : (z.im : ℂ) ≠ 0 := by exact_mod_cast hz
  rw [Matrix.det_fin_two]
  simp [hodgeAction, hodgeMatrix, Complex.normSq_apply]
  field_simp
  ring

/-- `g · hodgeAction z u = hodgeAction w u · g` when `g N_z = N_w g`. -/
theorem mul_hodgeAction_eq {z w : ℂ} {g : Matrix (Fin 2) (Fin 2) ℂ}
    (h : g * hodgeMatrix z = hodgeMatrix w * g) (u : ℂ) :
    g * hodgeAction z u = hodgeAction w u * g := by
  simp only [hodgeAction, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul, h]

/-- `ψ (m h, m' h) = |u|² ψ (m, m')`: `h'` takes values in the similitudes of `ψ'`. -/
theorem psiSplit_mul_hodgeAction {z : ℂ} (hz : z.im ≠ 0) (u : ℂ)
    (γ m m' : Matrix (Fin 2) (Fin 2) ℂ) :
    psiSplit γ (m * hodgeAction z u) (m' * hodgeAction z u) =
      Complex.normSq u * psiSplit γ m m' :=
  psiSplit_mul_right (hodgeAction_map_conj z u) (hodgeAction_det hz u) γ m m'

lemma hodgeColumn_smul (z c : ℂ) (v : Fin 2 → ℂ) :
    hodgeColumn z (c • v) = c • hodgeColumn z v := by
  ext i j
  simp [hodgeColumn, mul_assoc]

lemma hodgeColumn_add (z : ℂ) (v v' : Fin 2 → ℂ) :
    hodgeColumn z (v + v') = hodgeColumn z v + hodgeColumn z v' := by
  ext i j
  simp [hodgeColumn, add_mul]

/-- **The Hodge types.** `h(u)` acts by `u` on the part of the row `(1, −z)` and by `ū` on the part
of the row `(1, −z̄)`. -/
theorem hodgeColumn_mul_hodgeAction {z : ℂ} (hz : z.im ≠ 0) (u : ℂ) (v : Fin 2 → ℂ) :
    hodgeColumn z v * hodgeAction z u = hodgeColumn z (u • v) ∧
      hodgeColumn (starRingEnd ℂ z) v * hodgeAction z u =
        hodgeColumn (starRingEnd ℂ z) (starRingEnd ℂ u • v) := by
  obtain ⟨h1, h2⟩ := hodgeColumn_mul_hodgeMatrix hz v
  have hu : u = (u.re : ℂ) + (u.im : ℂ) * Complex.I := (Complex.re_add_im u).symm
  have hu' : starRingEnd ℂ u = (u.re : ℂ) - (u.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  constructor
  · rw [hodgeAction, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, h1,
      hodgeColumn_smul, hodgeColumn_smul]
    conv_rhs => rw [hu]
    module
  · rw [hodgeAction, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, h2,
      hodgeColumn_smul, hodgeColumn_smul, hu']
    module

/-! ### The trace condition -/

/-- The two coordinates of `m` in `M₂(ℂ) = ℂ² (1, −z) ⊕ ℂ² (1, −z̄)`. -/
def hodgeCoord (z : ℂ) (m : Matrix (Fin 2) (Fin 2) ℂ) : (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  (fun i ↦ -(m i 0 * starRingEnd ℂ z + m i 1) / (z - starRingEnd ℂ z),
    fun i ↦ (m i 0 * z + m i 1) / (z - starRingEnd ℂ z))

/-- `hodgeCoord` is the pair of `exists_unique_hodgeColumn`. -/
theorem hodgeCoord_eq {z : ℂ} (hz : z.im ≠ 0) {m : Matrix (Fin 2) (Fin 2) ℂ}
    {v : (Fin 2 → ℂ) × (Fin 2 → ℂ)}
    (h : m = hodgeColumn z v.1 + hodgeColumn (starRingEnd ℂ z) v.2) : hodgeCoord z m = v := by
  have hd : z - starRingEnd ℂ z ≠ 0 := by
    intro h0
    have h1 : (z - starRingEnd ℂ z).im = 0 := by rw [h0]; simp
    simp at h1
    exact hz (by linarith)
  have h0 (i : Fin 2) : m i 0 = v.1 i + v.2 i := by
    have := congrFun (congrFun h i) 0
    simpa [hodgeColumn] using this
  have h1 (i : Fin 2) : m i 1 = -(v.1 i * z) - v.2 i * starRingEnd ℂ z := by
    have := congrFun (congrFun h i) 1
    simpa [hodgeColumn, sub_eq_add_neg] using this
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp only [hodgeCoord]
    rw [h0, h1, div_eq_iff hd]
    ring
  · simp only [hodgeCoord]
    rw [h0, h1, div_eq_iff hd]
    ring

theorem hodgeCoord_spec {z : ℂ} (hz : z.im ≠ 0) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    m = hodgeColumn z (hodgeCoord z m).1 + hodgeColumn (starRingEnd ℂ z) (hodgeCoord z m).2 := by
  obtain ⟨v, hv, -⟩ := exists_unique_hodgeColumn hz m
  rw [hodgeCoord_eq hz hv]
  exact hv

/-- The coordinates of the Lie algebra at the split place: `m ↦ (v₁, \bar v₂)`. -/
def lieCoord (z : ℂ) (m : Matrix (Fin 2) (Fin 2) ℂ) : (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  ((hodgeCoord z m).1, fun i ↦ starRingEnd ℂ ((hodgeCoord z m).2 i))

theorem lieCoord_add {z : ℂ} (hz : z.im ≠ 0) (m m' : Matrix (Fin 2) (Fin 2) ℂ) :
    lieCoord z (m + m') = lieCoord z m + lieCoord z m' := by
  have h : hodgeCoord z (m + m') = hodgeCoord z m + hodgeCoord z m' := by
    refine hodgeCoord_eq hz ?_
    conv_lhs => rw [hodgeCoord_spec hz m, hodgeCoord_spec hz m']
    simp only [Prod.fst_add, Prod.snd_add, hodgeColumn_add]
    abel
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · simp [lieCoord, h]
  · simp [lieCoord, h]

theorem lieCoord_injective {z : ℂ} (hz : z.im ≠ 0) : Function.Injective (lieCoord z) := by
  intro m m' h
  have h1 : (hodgeCoord z m).1 = (hodgeCoord z m').1 :=
    show (lieCoord z m).1 = (lieCoord z m').1 from congrArg Prod.fst h
  have h2 : (hodgeCoord z m).2 = (hodgeCoord z m').2 := by
    funext i
    have := congrFun (show (lieCoord z m).2 = (lieCoord z m').2 from congrArg Prod.snd h) i
    exact (starRingEnd ℂ).injective this
  rw [hodgeCoord_spec hz m, hodgeCoord_spec hz m', h1, h2]

theorem lieCoord_surjective {z : ℂ} (hz : z.im ≠ 0) : Function.Surjective (lieCoord z) := by
  intro v
  refine ⟨hodgeColumn z v.1 + hodgeColumn (starRingEnd ℂ z) (fun i ↦ starRingEnd ℂ (v.2 i)), ?_⟩
  have h := hodgeCoord_eq hz (m := hodgeColumn z v.1 +
    hodgeColumn (starRingEnd ℂ z) (fun i ↦ starRingEnd ℂ (v.2 i)))
    (v := (v.1, fun i ↦ starRingEnd ℂ (v.2 i))) rfl
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · simp [lieCoord, h]
  · simp [lieCoord, h]

/-- The complex structure `N_z` is multiplication by `i` in the coordinates of the Lie algebra. -/
theorem lieCoord_mul_hodgeMatrix {z : ℂ} (hz : z.im ≠ 0) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    lieCoord z (m * hodgeMatrix z) = Complex.I • lieCoord z m := by
  have h : hodgeCoord z (m * hodgeMatrix z) =
      (Complex.I • (hodgeCoord z m).1, (-Complex.I) • (hodgeCoord z m).2) := by
    refine hodgeCoord_eq hz ?_
    conv_lhs => rw [hodgeCoord_spec hz m]
    rw [add_mul, (hodgeColumn_mul_hodgeMatrix hz _).1, (hodgeColumn_mul_hodgeMatrix hz _).2]
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · simp [lieCoord, h]
  · simp [lieCoord, h]

/-- Left multiplication by `ℓ` is `(ℓ, \bar ℓ)` in the coordinates of the Lie algebra. -/
theorem lieCoord_mul_left {z : ℂ} (hz : z.im ≠ 0) (ℓ m : Matrix (Fin 2) (Fin 2) ℂ) :
    lieCoord z (ℓ * m) =
      (ℓ *ᵥ (lieCoord z m).1, ℓ.map (starRingEnd ℂ) *ᵥ (lieCoord z m).2) := by
  have h : hodgeCoord z (ℓ * m) = (ℓ *ᵥ (hodgeCoord z m).1, ℓ *ᵥ (hodgeCoord z m).2) := by
    refine hodgeCoord_eq hz ?_
    conv_lhs => rw [hodgeCoord_spec hz m]
    rw [mul_add, mul_hodgeColumn, mul_hodgeColumn]
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · simp [lieCoord, h]
  · simp [lieCoord, h, Matrix.mulVec, dotProduct]

/-- **The trace condition at the split place**: `ℓ` acts on the Lie algebra `ℂ² ⊕ \bar{ℂ²}` with
trace `tr ℓ + \overline{tr ℓ}`. -/
theorem trace_lie_split (ℓ : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.trace ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))
        ((Matrix.toLin' ℓ).prodMap (Matrix.toLin' (ℓ.map (starRingEnd ℂ)))) =
      ℓ.trace + starRingEnd ℂ ℓ.trace := by
  rw [LinearMap.trace_prodMap', LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2)),
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2)), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin']
  simp [Matrix.trace]

/-- The coordinates of the Lie algebra at a definite place: the two columns. -/
def colCoord (m : Matrix (Fin 2) (Fin 2) ℂ) : (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  (fun i ↦ m i 0, fun i ↦ m i 1)

theorem colCoord_injective : Function.Injective colCoord := by
  intro m m' h
  ext i j
  fin_cases j
  · exact congrFun (congrArg Prod.fst h) i
  · exact congrFun (congrArg Prod.snd h) i

theorem colCoord_smul (c : ℂ) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    colCoord (c • m) = c • colCoord m := rfl

theorem colCoord_mul_left (ℓ m : Matrix (Fin 2) (Fin 2) ℂ) :
    colCoord (ℓ * m) = (ℓ *ᵥ (colCoord m).1, ℓ *ᵥ (colCoord m).2) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    simp [colCoord, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- **The trace condition at a definite place**: `ℓ` acts on the Lie algebra `ℂ² ⊕ ℂ²` with trace
`2 tr ℓ`. -/
theorem trace_lie_def (ℓ : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.trace ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))
        ((Matrix.toLin' ℓ).prodMap (Matrix.toLin' ℓ)) = 2 * ℓ.trace := by
  rw [LinearMap.trace_prodMap', LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2)),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  ring

end New.Colmez.PELHodge

end
