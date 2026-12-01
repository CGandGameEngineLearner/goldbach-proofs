import New.Colmez.GlobalDiagonalFactor
import New.Colmez.LocalWeilDiagonal

/-!
# The partial theta series is invariant under the rational diagonal matrices

Setting of `AdelicTheta.lean`.  Let the adelic Weil datum `𝒟` *have discriminant* `δ ∈ K^×` in
dimension `2m` (`AdelicWeilDatum.HasDisc`): its local quadratic characters are the Hilbert symbols
`χ_w = (δ, ·)_w` and `(-1)^m δ` is totally positive (the discriminant of a positive definite
form).  Then for `a ∈ K^×` and `m(a) = diag(a, a⁻¹) ∈ SL₂(K) ⊂ GL₂(𝔸_K)`:

* `weilRep_ratM_apply_ratPoint`: `r(m(a)) Φ(x, u) = Φ(a x, u)` at the rational points — the local
  scalars `χ_w(a) |a|_w^m` and `σ_v(a)^m` multiply to `1` (`finprod_diagFactor`, from
  `diag_scalar_prod`: Hilbert reciprocity and the product formula);
* **`theta_ratM_mul`**: `θ(m(a) g, u, Φ) = θ(g, u, Φ)` (re-indexing the sum by `x ↦ a x`).

Together with `theta_ratN_mul` the partial theta series of Yuan–Zhang §6.1 is invariant under
the rational upper triangular subgroup of `SL₂`.  The hypotheses are satisfied by the binary
forms `s₁ x² + s₂ z²` with totally positive coefficients and by their orthogonal sums
(`isRational_ofPair`, `hasDisc_ofPair`, `IsRational.sum`, `HasDisc.sum`).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Matrix Filter RestrictedTensor Complex Function

section Proj

variable (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- The rational diagonal element `m(a) = diag(a, a⁻¹)` of `SL₂(K) ⊂ GL₂(𝔸_K)`. -/
def ratM (a : Kˣ) : GL (Fin 2) (AdeleRing (𝓞 K) K) :=
  GeneralLinearGroup.map (algebraMap K (AdeleRing (𝓞 K) K)) (SpecialLinearGroup.toGL (sl2M a))

omit [NumberField.IsTotallyReal K] in
lemma evalFiniteGL_ratM (w : FinPlace K) (a : Kˣ) :
    evalFiniteGL K w (ratM K a) = SpecialLinearGroup.toGL (sl2M (locUnit w a)) := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  have key : ∀ y : K, evalFinite K w (algebraMap K (AdeleRing (𝓞 K) K) y) =
      algebraMap K (LocField w) y := fun _ ↦ rfl
  change evalFinite K w (algebraMap K (AdeleRing (𝓞 K) K) ((sl2M a).1 i j)) =
    (sl2M (locUnit w a)).1 i j
  rw [key, sl2M_val, sl2M_val]
  fin_cases i <;> fin_cases j <;> simp [coe_locUnit]

/-- An element of `K^×` as a unit of `ℝ` at a real place. -/
def realUnit (v : InfinitePlace K) (a : Kˣ) : ℝˣ := Units.map (realEmb K v).toMonoidHom a

omit [NumberField K] in
lemma coe_realUnit (v : InfinitePlace K) (a : Kˣ) :
    ((realUnit K v a : ℝˣ) : ℝ) = realEmb K v (a : K) := rfl

lemma realGL_ratM (v : InfinitePlace K) (a : Kˣ) :
    realGL K v (ratM K a) = SpecialLinearGroup.toGL (sl2M (realUnit K v a)) := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  change InfinitePlace.Completion.extensionEmbeddingOfIsReal (NumberField.IsTotallyReal.isReal v)
      (evalInfinite K v (algebraMap K (AdeleRing (𝓞 K) K) ((sl2M a).1 i j))) =
    (sl2M (realUnit K v a)).1 i j
  rw [extensionEmbedding_evalInfinite_algebraMap, sl2M_val, sl2M_val]
  fin_cases i <;> fin_cases j <;> simp [coe_realUnit]

end Proj

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K] {n : Type}
  [Fintype n]

/-- Multiplication by `a ∈ K^×` on `K^n`. -/
def scaleEquiv (a : Kˣ) : (n → K) ≃ (n → K) where
  toFun x i := (a : K) * x i
  invFun x i := ((a⁻¹ : Kˣ) : K) * x i
  left_inv x := by
    funext i
    change ((a⁻¹ : Kˣ) : K) * ((a : K) * x i) = x i
    rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by
    funext i
    change (a : K) * (((a⁻¹ : Kˣ) : K) * x i) = x i
    rw [← mul_assoc, Units.mul_inv, one_mul]

omit [NumberField.IsTotallyReal K] in
/-- Finite place: the operator of `m(a)` at a rational point. -/
lemma finRep_ratM_apply {w : FinPlace K} (D : WeilDatum K w n) (a : Kˣ) (x : n → K) (u : Kˣ)
    (φ : simSpace K w n) :
    (D.simRepGL (evalFiniteGL K w (ratM K a)) φ : (n → LocField w) × (LocField w)ˣ → ℂ)
        (fun i ↦ algebraMap K (LocField w) (x i), locUnit w u) =
      D.chiC (locUnit w a) * WeilDatum.modC (K := K) (locUnit w a) ^ D.m *
        (φ : (n → LocField w) × (LocField w)ˣ → ℂ)
          (fun i ↦ algebraMap K (LocField w) ((a : K) * x i), locUnit w u) := by
  rw [evalFiniteGL_ratM, WeilDatum.simRepGL_sl2M_apply]
  simp only [map_mul, coe_locUnit]

/-- Real place: the operator of `m(a)` at a rational point. -/
lemma realRep_ratM_apply (v : InfinitePlace K) (D : RealWeilDatum n) (a : Kˣ) (x : n → K)
    (u : Kˣ) (φ : D.simSpace) :
    (D.simRepGL (realGL K v (ratM K a)) φ : (n → ℝ) × ℝˣ → ℂ)
        (fun i ↦ realEmb K v (x i), Units.map (realEmb K v).toMonoidHom u) =
      ((realEmb K v (a : K) : ℝ) : ℂ) ^ D.m *
        (φ : (n → ℝ) × ℝˣ → ℂ)
          (fun i ↦ realEmb K v ((a : K) * x i), Units.map (realEmb K v).toMonoidHom u) := by
  rw [realGL_ratM, RealWeilDatum.simRepGL_sl2M_apply]
  simp only [map_mul, coe_realUnit]

variable [Algebra K Ω]

/-- The local scalars of `r(m(a))`: `(δ, a)_w |a|_w^m` at a finite place, `σ_v(a)^m` at a real
place. -/
def diagFactor (m : ℕ) (δ a : Kˣ) : Place K → ℂ
  | .inl w => (((hilbertSymbol w δ (locUnit w a) : ℤˣ) : ℤ) : ℂ) *
      ((haarMod K w (locUnit w a) : ℝ) : ℂ) ^ m
  | .inr v => ((realEmb K v (a : K) : ℝ) : ℂ) ^ m

omit [NumberField.IsTotallyReal K] in
/-- The Hilbert symbol `(δ, a)_w` is `1` at all but finitely many places. -/
lemma finite_mulSupport_hilbertSymbol (δ a : Kˣ) :
    (mulSupport fun w : FinPlace K ↦ hilbertSymbol w δ (locUnit w a)).Finite :=
  (finite_mulSupport_abelianLift_artinAt (quadQZChar δ) a).subset fun w hw h1 ↦ by
    simp only [ideleAt_principalIdele] at h1
    exact hw ((hilbertSymbol_eq_one_iff w δ _).2 h1)

omit [NumberField.IsTotallyReal K] [Algebra K Ω] in
/-- The modulus `|a|_w` is `1` at all but finitely many places. -/
lemma finite_mulSupport_haarMod (a : Kˣ) :
    (mulSupport fun w : FinPlace K ↦ haarMod K w (locUnit w a)).Finite :=
  (finite_valued_ne_one K a).subset fun _ hw h1 ↦ hw (haarMod_eq_one_of_unit h1)

open scoped Classical in
/-- The finite set of places where `(δ, a)_w` or `|a|_w` is not `1`. -/
def diagBad (δ a : Kˣ) : Finset (FinPlace K) :=
  (finite_mulSupport_hilbertSymbol δ a).toFinset ∪ (finite_mulSupport_haarMod a).toFinset

omit [NumberField.IsTotallyReal K] in
lemma notMem_diagBad {δ a : Kˣ} {w : FinPlace K} (hw : w ∉ diagBad δ a) :
    hilbertSymbol w δ (locUnit w a) = 1 ∧ haarMod K w (locUnit w a) = 1 := by
  simpa [diagBad, not_or] using hw

lemma mulSupport_diagFactor (m : ℕ) (δ a : Kˣ) :
    mulSupport (diagFactor m δ a) ⊆
      ((diagBad δ a).disjSum (Finset.univ : Finset (InfinitePlace K)) : Finset (Place K)) := by
  intro v hv
  rcases v with w | v
  · rw [Finset.mem_coe, Finset.inl_mem_disjSum]
    by_contra hw
    refine hv ?_
    change (((hilbertSymbol w δ (locUnit w a) : ℤˣ) : ℤ) : ℂ) *
      ((haarMod K w (locUnit w a) : ℝ) : ℂ) ^ m = 1
    rw [(notMem_diagBad hw).1, (notMem_diagBad hw).2]
    norm_num
  · rw [Finset.mem_coe, Finset.inr_mem_disjSum]
    exact Finset.mem_univ v

/-- **The scalars of `r(m(a))` multiply to `1`** over all places. -/
theorem finprod_diagFactor (m : ℕ) (δ a : Kˣ) (hδ : IsTotallyPositive ((-1) ^ m * δ.val)) :
    ∏ᶠ v, diagFactor m δ a v = 1 := by
  rw [finprod_eq_prod_of_mulSupport_subset _ (mulSupport_diagFactor m δ a),
    Finset.prod_disjSum]
  exact diag_scalar_prod m δ a hδ (diagBad δ a) fun w hw ↦ notMem_diagBad hw

namespace AdelicWeilDatum

/-- The adelic Weil datum has dimension `2m` and discriminant `δ`: the local characters are the
Hilbert symbols `(δ, ·)_w`, and `(-1)^m δ` is totally positive. -/
structure HasDisc (𝒟 : AdelicWeilDatum K n) (m : ℕ) (δ : Kˣ) : Prop where
  fin_m : ∀ w : FinPlace K, (𝒟.fin w).m = m
  real_m : ∀ v : InfinitePlace K, (𝒟.real v).m = m
  chi : ∀ (w : FinPlace K) (t : (LocField w)ˣ), (𝒟.fin w).χ t = hilbertSymbol w δ t
  pos : IsTotallyPositive ((-1) ^ m * δ.val)

variable {𝒟 : AdelicWeilDatum K n} {m : ℕ} {δ : Kˣ}

/-- At every place the local operator of `m(a)` at a rational point `(x, u)` is the local scalar
times the value at `(a x, u)`. -/
theorem locRep_ratM_apply (h𝒟 : 𝒟.HasDisc m δ) (a : Kˣ) (x : n → K) (u : Kˣ) (v : Place K)
    (φ : 𝒟.space v) :
    (𝒟.locRep v (placeProj K v (ratM K a)) φ : placeVar K n v → ℂ) (ratPoint x u v) =
      diagFactor m δ a v *
        (φ : placeVar K n v → ℂ) (ratPoint (scaleEquiv a x) u v) := by
  rcases v with w | v
  · have h := finRep_ratM_apply (𝒟.fin w) a x u φ
    rw [WeilDatum.chiC, h𝒟.chi w, h𝒟.fin_m w] at h
    exact h
  · have h := realRep_ratM_apply v (𝒟.real v) a x u φ
    rw [h𝒟.real_m v] at h
    exact h

/-- **`r(m(a)) Φ(x, u) = Φ(a x, u)` at the rational points** (`a ∈ K^×`). -/
theorem weilRep_ratM_apply_ratPoint (h𝒟 : 𝒟.HasDisc m δ) (a : Kˣ) (Φ : 𝒟.schwartz) (x : n → K)
    (u : Kˣ) :
    (𝒟.weilRep (ratM K a) Φ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) =
      (Φ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint (scaleEquiv a x) u) := by
  obtain ⟨Φ, hΦ⟩ := Φ
  refine Submodule.span_induction (p := fun Ψ hΨ ↦
    (𝒟.weilRep (ratM K a) ⟨Ψ, hΨ⟩ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) =
      Ψ (ratPoint (scaleEquiv a x) u)) ?_ ?_ ?_ ?_ hΦ
  · rintro Ψ ⟨φ, hφ, rfl⟩
    have h1 := 𝒟.weilRep_ptVec (ratM K a) hφ
    change (𝒟.weilRep (ratM K a) (ptVec hφ) : (∀ v : Place K, placeVar K n v) → ℂ)
      (ratPoint x u) = _
    rw [h1]
    exact pureTensor_eq_of_mul' (diagFactor m δ a)
      (fun v ↦ locRep_ratM_apply h𝒟 a x u v (φ v))
      ((Finset.finite_toSet _).subset (mulSupport_diagFactor m δ a))
      (finprod_diagFactor m δ a h𝒟.pos)
  · have : (⟨0, 𝒟.schwartz.zero_mem⟩ : 𝒟.schwartz) = 0 := rfl
    rw [this, map_zero]
    rfl
  · intro Ψ Ψ' hΨ hΨ' h h'
    have : (⟨Ψ + Ψ', 𝒟.schwartz.add_mem hΨ hΨ'⟩ : 𝒟.schwartz) = ⟨Ψ, hΨ⟩ + ⟨Ψ', hΨ'⟩ := rfl
    rw [this, map_add]
    change (𝒟.weilRep (ratM K a) ⟨Ψ, hΨ⟩ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) +
      (𝒟.weilRep (ratM K a) ⟨Ψ', hΨ'⟩ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) = _
    rw [h, h']
    rfl
  · intro c Ψ hΨ h
    have : (⟨c • Ψ, 𝒟.schwartz.smul_mem c hΨ⟩ : 𝒟.schwartz) = c • ⟨Ψ, hΨ⟩ := rfl
    rw [this, map_smul]
    change c * (𝒟.weilRep (ratM K a) ⟨Ψ, hΨ⟩ : (∀ v : Place K, placeVar K n v) → ℂ)
      (ratPoint x u) = _
    rw [h]
    rfl

/-- **The partial theta series is invariant under the rational diagonal matrices of `SL₂`**:
`θ(m(a) g, u, Φ) = θ(g, u, Φ)` for `a ∈ K^×`. -/
theorem theta_ratM_mul (h𝒟 : 𝒟.HasDisc m δ) (a : Kˣ) (g : GL (Fin 2) (AdeleRing (𝓞 K) K))
    (u : Kˣ) (Φ : 𝒟.schwartz) : 𝒟.theta (ratM K a * g) u Φ = 𝒟.theta g u Φ := by
  unfold theta
  have h1 : ∀ x : n → K,
      (𝒟.weilRep (ratM K a * g) Φ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) =
        (𝒟.weilRep g Φ : (∀ v : Place K, placeVar K n v) → ℂ)
          (ratPoint (scaleEquiv a x) u) := by
    intro x
    rw [map_mul, mul_apply_eq_comp]
    exact weilRep_ratM_apply_ratPoint h𝒟 a _ x u
  rw [tsum_congr h1]
  exact (scaleEquiv a).tsum_eq fun y ↦
    (𝒟.weilRep g Φ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint y u)

end AdelicWeilDatum

end ERH.Colmez
