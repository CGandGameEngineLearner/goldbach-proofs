import New.Colmez.ThetaPoisson

/-!
# The theta series under `GL₂(K)`

For a rational adelic Weil datum `𝒟` with a discriminant over a totally real field `K`:

* `ratD a` is the rational element `d(a) = diag(1, a)` of `GL₂(K) ⊂ GL₂(𝔸_K)`, `a ∈ K^×`;
* `weilRep_ratD_apply_ratPoint`: `r(d(a)) Φ(x, u) = Φ(x, a⁻¹ u)` at the rational points — the
  local scalars `|a|_v^{-m/2}` multiply to `1` by the product formula;
* **`theta_ratD_mul`**: `θ(d(a) g, u, Φ) = θ(g, a⁻¹ u, Φ)`;
* **`theta_ratGL_mul`**: `θ(γ g, u, Φ) = θ(g, (det γ)⁻¹ u, Φ)` for every `γ ∈ GL₂(K)`.

With `theta_ratSL_mul` this is the behaviour of the partial theta series of Yuan–Zhang §6.1 under
`GL₂(K)`: the sum of `θ(g, u, Φ)` over `u` in a set of orbits of `K^×` is left `GL₂(K)`-invariant
term by term.  The sum over `u` itself (which needs support conditions in `u`) is not in this
file.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Matrix Filter RestrictedTensor Complex Function

section GL2

variable {F : Type*} [Field F]

/-- The matrix `d(a) = diag(1, a)` of `GL₂(F)`. -/
def gl2D (a : Fˣ) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, (a : F)] (by simp [det_fin_two])

lemma gl2D_val (a : Fˣ) : (gl2D a).1 = !![1, 0; 0, (a : F)] := rfl

lemma det_gl2D (a : Fˣ) : GeneralLinearGroup.det (gl2D a) = a := by
  refine Units.ext ?_
  rw [GeneralLinearGroup.val_det_apply, gl2D_val]
  simp [det_fin_two]

lemma gl2ToSL_gl2D (a : Fˣ) : gl2ToSL (gl2D a) = 1 := by
  refine sl2_ext ?_ ?_ ?_ ?_
  · rw [gl2ToSL_00, gl2D_val]
    simp
  · rw [gl2ToSL_01, gl2D_val]
    simp
  · rw [gl2ToSL_10, gl2D_val]
    simp
  · rw [gl2ToSL_11, det_gl2D, gl2D_val]
    simp

/-- Every `γ ∈ GL₂(F)` is `h · d(det γ)` with `h ∈ SL₂(F)`. -/
lemma gl2_eq_toGL_mul_gl2D (γ : GL (Fin 2) F) :
    γ = SpecialLinearGroup.toGL (gl2ToSL γ) * gl2D (GeneralLinearGroup.det γ) := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  rw [gl2_mul_apply, gl2D_val]
  have e01 := gl2ToSL_01 γ
  have e11 := gl2ToSL_11 γ
  have hinv : (((GeneralLinearGroup.det γ)⁻¹ : Fˣ) : F) *
      ((GeneralLinearGroup.det γ : Fˣ) : F) = 1 := Units.inv_mul _
  fin_cases i <;> fin_cases j
  · change γ.1 0 0 = (gl2ToSL γ).1 0 0 * 1 + (gl2ToSL γ).1 0 1 * 0
    rw [gl2ToSL_00]
    ring
  · change γ.1 0 1 = (gl2ToSL γ).1 0 0 * 0 +
      (gl2ToSL γ).1 0 1 * ((GeneralLinearGroup.det γ : Fˣ) : F)
    rw [e01, mul_assoc, hinv]
    ring
  · change γ.1 1 0 = (gl2ToSL γ).1 1 0 * 1 + (gl2ToSL γ).1 1 1 * 0
    rw [gl2ToSL_10]
    ring
  · change γ.1 1 1 = (gl2ToSL γ).1 1 0 * 0 +
      (gl2ToSL γ).1 1 1 * ((GeneralLinearGroup.det γ : Fˣ) : F)
    rw [e11, mul_assoc, hinv]
    ring

end GL2

section Proj

variable (K : Type) [Field K] [NumberField K]

/-- `GL₂(K) → GL₂(𝔸_K)`. -/
def ratGL : GL (Fin 2) K →* GL (Fin 2) (AdeleRing (𝓞 K) K) :=
  GeneralLinearGroup.map (algebraMap K (AdeleRing (𝓞 K) K))

/-- The rational element `d(a) = diag(1, a)` of `GL₂(K) ⊂ GL₂(𝔸_K)`. -/
def ratD (a : Kˣ) : GL (Fin 2) (AdeleRing (𝓞 K) K) := ratGL K (gl2D a)

lemma ratSL_eq (h : SpecialLinearGroup (Fin 2) K) :
    ratSL K h = ratGL K (SpecialLinearGroup.toGL h) := rfl

lemma evalFiniteGL_ratD (w : FinPlace K) (a : Kˣ) :
    evalFiniteGL K w (ratD K a) = gl2D (locUnit w a) := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  have key : ∀ y : K, evalFinite K w (algebraMap K (AdeleRing (𝓞 K) K) y) =
      algebraMap K (LocField w) y := fun _ ↦ rfl
  change evalFinite K w (algebraMap K (AdeleRing (𝓞 K) K) ((gl2D a).1 i j)) =
    (gl2D (locUnit w a)).1 i j
  rw [key, gl2D_val, gl2D_val]
  fin_cases i <;> fin_cases j <;> simp [coe_locUnit]

lemma realGL_ratD [NumberField.IsTotallyReal K] (v : InfinitePlace K) (a : Kˣ) :
    realGL K v (ratD K a) = gl2D (realUnit K v a) := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  change InfinitePlace.Completion.extensionEmbeddingOfIsReal (NumberField.IsTotallyReal.isReal v)
      (evalInfinite K v (algebraMap K (AdeleRing (𝓞 K) K) ((gl2D a).1 i j))) =
    (gl2D (realUnit K v a)).1 i j
  rw [extensionEmbedding_evalInfinite_algebraMap, gl2D_val, gl2D_val]
  fin_cases i <;> fin_cases j <;> simp [coe_realUnit]

end Proj

/-- `∏ f i ^ r = (∏ f i) ^ r` for positive reals. -/
lemma prod_rpow_const {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) (r : ℝ) :
    ∏ i ∈ s, f i ^ r = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      Real.mul_rpow (hf a (Finset.mem_insert_self a s)).le
        (Finset.prod_nonneg fun i hi ↦ (hf i (Finset.mem_insert_of_mem hi)).le)]

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K] {n : Type}
  [Fintype n]

omit [NumberField.IsTotallyReal K] in
/-- Finite place: the operator of `d(a)` at a rational point. -/
lemma finRep_ratD_apply {w : FinPlace K} (D : WeilDatum K w n) (a : Kˣ) (x : n → K) (u : Kˣ)
    (φ : simSpace K w n) :
    (D.simRepGL (evalFiniteGL K w (ratD K a)) φ : (n → LocField w) × (LocField w)ˣ → ℂ)
        (fun i ↦ algebraMap K (LocField w) (x i), locUnit w u) =
      D.simScalar (locUnit w a) *
        (φ : (n → LocField w) × (LocField w)ˣ → ℂ)
          (fun i ↦ algebraMap K (LocField w) (x i), locUnit w (a⁻¹ * u)) := by
  rw [evalFiniteGL_ratD, WeilDatum.simRepGL_apply, gl2ToSL_gl2D, det_gl2D, WeilDatum.RS_one,
    one_mul]
  have hu : (locUnit w a)⁻¹ * locUnit w u = locUnit w (a⁻¹ * u) := by
    unfold locUnit
    rw [map_mul, map_inv]
  rw [← hu]
  rfl

/-- Real place: the operator of `d(a)` at a rational point. -/
lemma realRep_ratD_apply (v : InfinitePlace K) (D : RealWeilDatum n) (a : Kˣ) (x : n → K)
    (u : Kˣ) (φ : D.simSpace) :
    (D.simRepGL (realGL K v (ratD K a)) φ : (n → ℝ) × ℝˣ → ℂ)
        (fun i ↦ realEmb K v (x i), realUnit K v u) =
      D.simScalar (realUnit K v a) *
        (φ : (n → ℝ) × ℝˣ → ℂ) (fun i ↦ realEmb K v (x i), realUnit K v (a⁻¹ * u)) := by
  rw [realGL_ratD, RealWeilDatum.simRepGL_apply, gl2ToSL_gl2D, det_gl2D, RealWeilDatum.RS_one,
    one_mul]
  have hu : (realUnit K v a)⁻¹ * realUnit K v u = realUnit K v (a⁻¹ * u) := by
    unfold realUnit
    rw [map_mul, map_inv]
  rw [← hu]
  rfl

/-- The local scalars `|a|_v^{-m/2}` of `r(d(a))`. -/
def simFactor (m : ℕ) (a : Kˣ) : Place K → ℂ
  | .inl w => ((haarMod K w (locUnit w a) ^ (-(m : ℝ) / 2) : ℝ) : ℂ)
  | .inr v => ((|realEmb K v (a : K)| ^ (-(m : ℝ) / 2) : ℝ) : ℂ)

lemma mulSupport_simFactor (m : ℕ) (a : Kˣ) :
    mulSupport (simFactor m a) ⊆
      (((finite_mulSupport_haarMod a).toFinset.disjSum
        (Finset.univ : Finset (InfinitePlace K)) : Finset (Place K)) : Set (Place K)) := by
  intro v hv
  rcases v with w | v
  · rw [Finset.mem_coe, Finset.inl_mem_disjSum, Set.Finite.mem_toFinset]
    intro h1
    have h1' : haarMod K w (locUnit w a) = 1 := h1
    refine hv ?_
    change ((haarMod K w (locUnit w a) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) = 1
    rw [h1', Real.one_rpow, Complex.ofReal_one]
  · rw [Finset.mem_coe, Finset.inr_mem_disjSum]
    exact Finset.mem_univ v

/-- **The scalars of `r(d(a))` multiply to `1`** (product formula). -/
theorem finprod_simFactor (m : ℕ) (a : Kˣ) : ∏ᶠ v, simFactor (K := K) m a v = 1 := by
  rw [finprod_eq_prod_of_mulSupport_subset _ (mulSupport_simFactor m a), Finset.prod_disjSum]
  change (∏ w ∈ (finite_mulSupport_haarMod a).toFinset,
      ((haarMod K w (locUnit w a) ^ (-(m : ℝ) / 2) : ℝ) : ℂ)) *
    ∏ v : InfinitePlace K, ((|realEmb K v (a : K)| ^ (-(m : ℝ) / 2) : ℝ) : ℂ) = 1
  rw [← Complex.ofReal_prod, ← Complex.ofReal_prod, ← Complex.ofReal_mul,
    prod_rpow_const _ _ (fun w _ ↦ haarMod_pos K w _),
    prod_rpow_const _ _ (fun v _ ↦ abs_pos.2 ((map_ne_zero (realEmb K v)).2 a.ne_zero)),
    ← Real.mul_rpow (Finset.prod_nonneg fun w _ ↦ (haarMod_pos K w _).le)
      (Finset.prod_nonneg fun v _ ↦ abs_nonneg _)]
  have h1 : ∏ w ∈ (finite_mulSupport_haarMod a).toFinset, haarMod K w (locUnit w a) =
      ∏ᶠ w : FinPlace K, haarMod K w (locUnit w a) :=
    (finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦ by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact hw).symm
  have h2 : ∏ v : InfinitePlace K, |realEmb K v (a : K)| =
      |((Algebra.norm ℚ (a : K) : ℚ) : ℝ)| := by
    rw [norm_eq_prod_realEmb, Finset.abs_prod]
  rw [h1, h2, finprod_haarMod_mul_abs_norm a, Real.one_rpow, Complex.ofReal_one]

namespace AdelicWeilDatum

variable [Algebra K Ω] {𝒟 : AdelicWeilDatum K n} {m : ℕ} {δ : Kˣ} {s : n → Kˣ}

/-- At every place the local operator of `d(a)` at a rational point `(x, u)` is the local scalar
times the value at `(x, a⁻¹ u)`. -/
theorem locRep_ratD_apply (h𝒟 : 𝒟.HasDisc m δ) (a : Kˣ) (x : n → K) (u : Kˣ) (v : Place K)
    (φ : 𝒟.space v) :
    (𝒟.locRep v (placeProj K v (ratD K a)) φ : placeVar K n v → ℂ) (ratPoint x u v) =
      simFactor m a v * (φ : placeVar K n v → ℂ) (ratPoint x (a⁻¹ * u) v) := by
  rcases v with w | v
  · have h := finRep_ratD_apply (𝒟.fin w) a x u φ
    rw [WeilDatum.simScalar, h𝒟.fin_m w] at h
    exact h
  · have h := realRep_ratD_apply v (𝒟.real v) a x u φ
    rw [RealWeilDatum.simScalar, h𝒟.real_m v] at h
    exact h

/-- **`r(d(a)) Φ(x, u) = Φ(x, a⁻¹ u)` at the rational points** (`a ∈ K^×`). -/
theorem weilRep_ratD_apply_ratPoint (h𝒟 : 𝒟.HasDisc m δ) (a : Kˣ) (Φ : 𝒟.schwartz) (x : n → K)
    (u : Kˣ) :
    (𝒟.weilRep (ratD K a) Φ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) =
      (Φ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x (a⁻¹ * u)) := by
  obtain ⟨Φ, hΦ⟩ := Φ
  refine Submodule.span_induction (p := fun Ψ hΨ ↦
    (𝒟.weilRep (ratD K a) ⟨Ψ, hΨ⟩ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) =
      Ψ (ratPoint x (a⁻¹ * u))) ?_ ?_ ?_ ?_ hΦ
  · rintro Ψ ⟨φ, hφ, rfl⟩
    have h1 := 𝒟.weilRep_ptVec (ratD K a) hφ
    change (𝒟.weilRep (ratD K a) (ptVec hφ) : (∀ v : Place K, placeVar K n v) → ℂ)
      (ratPoint x u) = _
    rw [h1]
    exact pureTensor_eq_of_mul' (simFactor m a)
      (fun v ↦ locRep_ratD_apply h𝒟 a x u v (φ v))
      ((Finset.finite_toSet _).subset (mulSupport_simFactor m a))
      (finprod_simFactor m a)
  · have : (⟨0, 𝒟.schwartz.zero_mem⟩ : 𝒟.schwartz) = 0 := rfl
    rw [this, map_zero]
    rfl
  · intro Ψ Ψ' hΨ hΨ' h h'
    have : (⟨Ψ + Ψ', 𝒟.schwartz.add_mem hΨ hΨ'⟩ : 𝒟.schwartz) = ⟨Ψ, hΨ⟩ + ⟨Ψ', hΨ'⟩ := rfl
    rw [this, map_add]
    change (𝒟.weilRep (ratD K a) ⟨Ψ, hΨ⟩ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) +
      (𝒟.weilRep (ratD K a) ⟨Ψ', hΨ'⟩ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) = _
    rw [h, h']
    rfl
  · intro c Ψ hΨ h
    have : (⟨c • Ψ, 𝒟.schwartz.smul_mem c hΨ⟩ : 𝒟.schwartz) = c • ⟨Ψ, hΨ⟩ := rfl
    rw [this, map_smul]
    change c * (𝒟.weilRep (ratD K a) ⟨Ψ, hΨ⟩ : (∀ v : Place K, placeVar K n v) → ℂ)
      (ratPoint x u) = _
    rw [h]
    rfl

/-- **The partial theta series under the rational `d(a)`**:
`θ(d(a) g, u, Φ) = θ(g, a⁻¹ u, Φ)`. -/
theorem theta_ratD_mul (h𝒟 : 𝒟.HasDisc m δ) (a : Kˣ) (g : GL (Fin 2) (AdeleRing (𝓞 K) K))
    (u : Kˣ) (Φ : 𝒟.schwartz) : 𝒟.theta (ratD K a * g) u Φ = 𝒟.theta g (a⁻¹ * u) Φ := by
  unfold theta
  refine tsum_congr fun x ↦ ?_
  rw [map_mul, mul_apply_eq_comp]
  exact weilRep_ratD_apply_ratPoint h𝒟 a _ x u

/-- **The partial theta series under `GL₂(K)`**:
`θ(γ g, u, Φ) = θ(g, (det γ)⁻¹ u, Φ)` for every `γ ∈ GL₂(K)`. -/
theorem theta_ratGL_mul (hrat : 𝒟.IsRational s) (hdisc : 𝒟.HasDisc m δ) (γ : GL (Fin 2) K)
    (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (u : Kˣ) (Φ : 𝒟.schwartz) :
    𝒟.theta (ratGL K γ * g) u Φ = 𝒟.theta g ((GeneralLinearGroup.det γ)⁻¹ * u) Φ := by
  have hγ : ratGL K γ = ratSL K (gl2ToSL γ) * ratD K (GeneralLinearGroup.det γ) := by
    rw [ratSL_eq, ratD, ← map_mul, ← gl2_eq_toGL_mul_gl2D]
  rw [hγ, mul_assoc, 𝒟.theta_ratSL_mul hrat hdisc, theta_ratD_mul hdisc]

end AdelicWeilDatum

end ERH.Colmez
