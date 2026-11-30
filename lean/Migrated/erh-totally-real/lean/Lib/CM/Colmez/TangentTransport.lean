import Lib.CM.Colmez.IsogenyFormula

/-!
# Transports of points with a tangent map, and the isogeny formula for them

erh-15's isogeny formula `IsFaltingsHeight.sub_eq_of_hom` is stated for an additive morphism
`f : A ⟶ B` of the integral group schemes. Its proof uses `f` only through three properties of the
maps `y ↦ y ≫ f` on the points over the complex embeddings and of the tangent map `M_f`:
holomorphic families go to holomorphic families, the chain rule with `σ(M_f)`, and `M_f` sends the
Lie lattice of `A` into that of `B`. A homomorphism of the generic fibres of two abelian schemes
has the same three properties (node (U): `map_genTangentMap_lieLattice_le`) without being known
to extend to the integral models.

`IsTangentTransport z z' Θ T` records the three properties for a family
`Θ σ : (points of A over σ) →+ (points of B over σ)` and a `K`-linear map `T`. Instances:
`IsTangentTransport.of_hom` (an additive morphism of the integral schemes) and
`IsTangentTransport.comp`. The statements below are erh-15's, with his proofs, for a transport:

* `mulVec_eq_of_transport`: `F ∘ P_A = P_B ∘ σ(T)`;
* `isPeriodDatum_det_transport`: the archimedean comparison;
* `IsFaltingsHeight.sub_eq_of_transport`:
  `x_B − x_A = (½ Σ_σ log #ker(Θ σ) − log [L_B : T L_A]) / [K : ℚ]`.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField MeasureTheory

variable {K : Type} [Field K] [NumberField K] {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]

/-- **A transport of points with a tangent map.** `Θ σ` sends the points of `A` over the complex
embedding `σ` additively to the points of `B` over `σ`; holomorphic families go to holomorphic
families; the derivatives of the coordinates `z'` along `Θ σ ∘ e` are `σ(T)` applied to the
derivatives of the coordinates `z` along `e`; and `T` sends the Lie lattice of `A` into the Lie
lattice of `B`. -/
structure IsTangentTransport {ι ι' : Type} [Fintype ι] [DecidableEq ι] {V : A.left.Opens}
    (z : ι → Γ(A.left, V)) {V' : B.left.Opens} (z' : ι' → Γ(B.left, V'))
    (Θ : ∀ σ : K →+* ℂ, (Over.mk (complexBase σ) ⟶ A) →+ (Over.mk (complexBase σ) ⟶ B))
    (T : (ι → K) →ₗ[K] (ι' → K)) : Prop where
  holomorphic : ∀ (σ : K →+* ℂ) {P : Type} [FinComplexSpace P]
    (e : P →+ (Over.mk (complexBase σ) ⟶ A)), HolomorphicAt (fun v ↦ (e v).left) 0 →
      HolomorphicAt (fun v ↦ (Θ σ (e v)).left) 0
  chain : ∀ (σ : K →+* ℂ) {P : Type} [FinComplexSpace P]
    (e : P →+ (Over.mk (complexBase σ) ⟶ A)), HolomorphicAt (fun v ↦ (e v).left) 0 → ∀ w : P,
      (fun j ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z' j) (of ℂ) (Θ σ (e v)).left) 0 w) =
        ((LinearMap.toMatrix' T).map σ).mulVec
          (fun i ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 w)
  lie : (lieLattice A z).map (T.restrictScalars (𝓞 K)) ≤ lieLattice B z'

variable {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B]
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {V' : B.left.Opens} {z' : ι → Γ(B.left, V')}
  {m : O → Matrix ι ι (of K)} {m' : O → Matrix ι ι (of K)}

/-- **An additive morphism of the integral schemes is a transport**, with its tangent map. -/
theorem IsTangentTransport.of_hom (f : A ⟶ B) [IsAdditive f]
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m') :
    IsTangentTransport z z' (fun σ ↦ compHom f (T := Over.mk (complexBase σ)))
      (tangentMapₗ f z' hz hz' (genDualBase_eq K)) where
  holomorphic _ _ _ _ he := he.comp_hom f.left
  chain σ _ _ e he w := fderiv_chart_comp_hom_eq_mulVec (O := O) f hz hz' σ e he w
  lie := map_tangentMap_lieLattice_le f hz hz'

omit [ModuleObj O A] [ModuleObj O B] in
/-- **The composite of two transports is a transport**, with the composite tangent map. -/
theorem IsTangentTransport.comp {D : Over (Spec (of (𝓞 K)))} [AddObj D] {ι'' : Type}
    {V'' : D.left.Opens} {z'' : ι'' → Γ(D.left, V'')}
    {Θ₁ : ∀ σ : K →+* ℂ, (Over.mk (complexBase σ) ⟶ A) →+ (Over.mk (complexBase σ) ⟶ B)}
    {Θ₂ : ∀ σ : K →+* ℂ, (Over.mk (complexBase σ) ⟶ B) →+ (Over.mk (complexBase σ) ⟶ D)}
    {T₁ : (ι → K) →ₗ[K] (ι → K)} {T₂ : (ι → K) →ₗ[K] (ι'' → K)}
    (h₁ : IsTangentTransport z z' Θ₁ T₁) (h₂ : IsTangentTransport z' z'' Θ₂ T₂) :
    IsTangentTransport z z'' (fun σ ↦ (Θ₂ σ).comp (Θ₁ σ)) (T₂ ∘ₗ T₁) where
  holomorphic σ _ _ e he := h₂.holomorphic σ ((Θ₁ σ).comp e) (h₁.holomorphic σ e he)
  chain σ _ _ e he w := by
    have e2 := h₂.chain σ ((Θ₁ σ).comp e) (h₁.holomorphic σ e he) w
    have e1 := h₁.chain σ e he w
    change (fun j ↦ fderiv ℂ
      (fun v ↦ PointFn.ofSection (z'' j) (of ℂ) (Θ₂ σ (Θ₁ σ (e v))).left) 0 w) = _
    change (fun j ↦ fderiv ℂ
      (fun v ↦ PointFn.ofSection (z'' j) (of ℂ) (Θ₂ σ (Θ₁ σ (e v))).left) 0 w) = _ at e2
    change (fun j ↦ fderiv ℂ
      (fun v ↦ PointFn.ofSection (z' j) (of ℂ) (Θ₁ σ (e v)).left) 0 w) = _ at e1
    rw [e2]
    change ((LinearMap.toMatrix' T₂).map σ).mulVec (fun j ↦ fderiv ℂ
      (fun v ↦ PointFn.ofSection (z' j) (of ℂ) (Θ₁ σ (e v)).left) 0 w) = _
    rw [e1, Matrix.mulVec_mulVec, LinearMap.toMatrix'_comp, Matrix.map_mul]
  lie := by
    rw [LinearMap.restrictScalars_comp, Submodule.map_comp]
    exact (Submodule.map_mono h₁.lie).trans h₂.lie

variable {Θ : ∀ σ : K →+* ℂ, (Over.mk (complexBase σ) ⟶ A) →+ (Over.mk (complexBase σ) ⟶ B)}
  {Tm : (ι → K) →ₗ[K] (ι → K)}

omit [ModuleObj O A] in
/-- **The period matrices along a homomorphism.** If `f ∘ e_A = e_B ∘ F` with `F` linear, `P_A`,
`P_B` inverse to the derivatives at `0` of the chart coordinates along `e_A`, `e_B`, and `M` the
matrix of the tangent map of `f`, then `F ∘ P_A = P_B ∘ σ(M)`. -/
lemma mulVec_eq_of_transport (hΘ : IsTangentTransport z z' Θ Tm)
    (hz' : IsLieChart B (genericBase K) V' z' m') {σ : K →+* ℂ}
    {e_A : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)}
    {e_B : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ B)}
    (h_holA : HolomorphicAt (fun v ↦ (e_A v).left) 0)
    (h_holB : HolomorphicAt (fun v ↦ (e_B v).left) 0)
    (F : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hF : ∀ v, e_B (F v) = Θ σ (e_A v)) {P_A P_B : Matrix ι ι ℂ}
    (hPB : P_B.det ≠ 0)
    (h_derA : ∀ (w : ι → ℂ) (i : ι),
      fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e_A v).left) 0 (P_A.mulVec w) = w i)
    (h_derB : ∀ (w : ι → ℂ) (i : ι),
      fderiv ℂ (fun v ↦ PointFn.ofSection (z' i) (of ℂ) (e_B v).left) 0 (P_B.mulVec w) = w i)
    (u : ι → ℂ) :
    F (P_A.mulVec u) =
      (P_B * (LinearMap.toMatrix' Tm).map σ).mulVec u := by
  -- the chain rule along `F`
  have h_zero_in : LandsIn (e_B 0).left V' := by
    rw [map_zero]
    exact hz'.zero_landsIn (specMap_comp_genericBase σ)
  have h_chain (j : ι) (w : ι → ℂ) :
      fderiv ℂ (fun v ↦ PointFn.ofSection (z' j) (of ℂ) (Θ σ (e_A v)).left) 0 w =
        fderiv ℂ (fun v ↦ PointFn.ofSection (z' j) (of ℂ) (e_B v).left) 0 (F w) := by
    have h_fun : (fun v ↦ PointFn.ofSection (z' j) (of ℂ) (Θ σ (e_A v)).left) =
        (fun v ↦ PointFn.ofSection (z' j) (of ℂ) (e_B v).left) ∘ F := by
      funext v
      simp [hF]
    have h_diff : DifferentiableAt ℂ (fun v ↦ PointFn.ofSection (z' j) (of ℂ) (e_B v).left)
        (F 0) := by
      rw [map_zero]
      exact (h_holB (PointFn.isRegularOn_ofSection (s := z' j)) h_zero_in).2.differentiableAt
    rw [h_fun, fderiv_comp (0 : ι → ℂ) h_diff F.differentiableAt, F.fderiv, map_zero]
    rfl
  -- `F (P_A u) = P_B y` for some `y`, and `y = σ(M) u` on applying the derivative
  obtain ⟨y, hy⟩ : ∃ y, P_B.mulVec y = F (P_A.mulVec u) :=
    ⟨P_B⁻¹.mulVec (F (P_A.mulVec u)), by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hPB), Matrix.one_mulVec]⟩
  have h_y : y = ((LinearMap.toMatrix' Tm).map σ).mulVec
      u := by
    have h1 := hΘ.chain σ e_A h_holA (P_A.mulVec u)
    rw [show (fun i ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e_A v).left) 0
      (P_A.mulVec u)) = u from funext fun i ↦ h_derA u i] at h1
    rw [← h1]
    funext j
    rw [h_chain j, ← hy, h_derB]
  rw [← hy, h_y, Matrix.mulVec_mulVec]

omit [NumberField K] [ModuleObj O A] [ModuleObj O B] [DecidableEq ι] [Fintype ι] in
/-- **The kernel of `f` on complex points and the index of the period lattices.** If `e_A` is onto
with kernel `Λ_A`, `e_B` has kernel `Λ_B`, and `e_B ∘ F = f ∘ e_A` with `F` a linear automorphism,
then the number of points of `A` over the complex base killed by `f` is the index of
`Λ' = F Λ_A` in `Λ_B`. -/
lemma card_ker_eq_relIndex_of_transport
    (Θ : ∀ σ : K →+* ℂ, (Over.mk (complexBase σ) ⟶ A) →+ (Over.mk (complexBase σ) ⟶ B))
    {σ : K →+* ℂ}
    {e_A : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)}
    {e_B : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ B)} {Λ_A Λ_B Λ' : Submodule ℤ (ι → ℂ)}
    (h_kerA : ∀ w, e_A w = 0 ↔ w ∈ Λ_A) (h_surjA : Function.Surjective e_A)
    (h_kerB : ∀ w, e_B w = 0 ↔ w ∈ Λ_B) (F : (ι → ℂ) ≃L[ℂ] (ι → ℂ))
    (hF : ∀ v, e_B (F v) = Θ σ (e_A v)) (hΛ' : ∀ w, w ∈ Λ' ↔ F.symm w ∈ Λ_A) :
    Nat.card (Θ σ).ker =
      Λ'.toAddSubgroup.relIndex Λ_B.toAddSubgroup := by
  -- the map `b ↦ e_A (F⁻¹ b)` from `Λ_B` onto the kernel
  let Φ : Λ_B.toAddSubgroup →+ (Θ σ).ker :=
    { toFun := fun b ↦ ⟨e_A (F.symm b), by
        rw [AddMonoidHom.mem_ker, ← hF, F.apply_symm_apply]
        exact (h_kerB _).2 b.2⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b ↦ Subtype.ext (by simp) }
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := h_surjA x
    have hb : F a ∈ Λ_B := by
      rw [← h_kerB, hF]
      exact hx
    exact ⟨⟨F a, hb⟩, Subtype.ext (by simp [Φ])⟩
  have hΦ_ker : Φ.ker = Λ'.toAddSubgroup.addSubgroupOf Λ_B.toAddSubgroup := by
    ext b
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    change (⟨e_A (F.symm b), _⟩ : (Θ σ).ker) = 0 ↔
      (b : ι → ℂ) ∈ Λ'
    rw [hΛ', ← h_kerA, Subtype.ext_iff]
    rfl
  rw [AddSubgroup.relIndex, ← hΦ_ker, AddSubgroup.index]
  exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective Φ hΦ_surj).toEquiv).symm

omit [ModuleObj O A] in
/-- **The archimedean comparison along a homomorphism.** Let the tangent map of `f` be bijective,
with matrix `M` over `K`, and let `(P_A, κ_A)`, `(P_B, κ_B)` be period data of `A`, `B` at `σ`.
Then `f` has finitely many, say `N ≥ 1`, points over the complex base in its kernel, and
`κ_B ^ g |det (P_B σ(M))|² = N · κ_A ^ g |det P_A|²`. -/
theorem isPeriodDatum_det_transport (hΘ : IsTangentTransport z z' Θ Tm)
    (hz' : IsLieChart B (genericBase K) V' z' m')
    (hT : Function.Bijective Tm) {σ : K →+* ℂ}
    {P_A P_B : Matrix ι ι ℂ} {κ_A κ_B : ℝ} (hPB : P_B.det ≠ 0)
    (hκA : 0 < κ_A) (hκB : 0 < κ_B) (hA : IsPeriodDatum A z σ P_A κ_A)
    (hB : IsPeriodDatum B z' σ P_B κ_B) :
    Nat.card (Θ σ).ker ≠ 0 ∧
      (κ_B : ℂ) ^ Fintype.card ι *
          (star (P_B * (LinearMap.toMatrix'
            Tm).map σ).det *
            (P_B * (LinearMap.toMatrix'
              Tm).map σ).det) =
        ((Nat.card (Θ σ).ker : ℝ) : ℂ) *
          ((κ_A : ℂ) ^ Fintype.card ι * (star P_A.det * P_A.det)) := by
  obtain ⟨e_A, Λ_A, D_A, h_kerA, h_surjA, h_holA, h_fundA, h_κA, h_derA, h_discA, -⟩ := hA
  obtain ⟨e_B, Λ_B, D_B, h_kerB, -, h_holB, h_fundB, h_κB, h_derB, h_discB, h_univB⟩ := hB
  set M := LinearMap.toMatrix' Tm with hM_def
  -- `f ∘ e_A` factors through `e_B`
  let γ : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ B) := (Θ σ).comp e_A
  have hγ : HolomorphicAt (fun v ↦ (γ v).left) 0 := hΘ.holomorphic σ e_A (h_holA 0)
  obtain ⟨F, hF⟩ := h_univB γ hγ
  have hF' (v : ι → ℂ) : e_B (F v) = Θ σ (e_A v) := hF v
  have h_rel := mulVec_eq_of_transport (O := O) hΘ hz' (h_holA 0) (h_holB 0) F hF' hPB h_derA h_derB
  -- determinants
  have hM_det : (M.map σ).det ≠ 0 := by
    have h1 : M.det ≠ 0 := by
      rw [hM_def, LinearMap.det_toMatrix']
      exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective _ hT)).ne_zero
    have h2 : (M.map σ).det = σ M.det := (RingHom.map_det σ M).symm
    rw [h2]
    exact (map_ne_zero σ).2 h1
  have h_lin : (F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) ∘ₗ Matrix.toLin' P_A =
      Matrix.toLin' (P_B * M.map σ) :=
    LinearMap.ext fun u ↦ by simpa using h_rel u
  have h_detF : LinearMap.det (F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) * P_A.det = (P_B * M.map σ).det := by
    rw [← LinearMap.det_toLin' P_A, ← LinearMap.det_comp, h_lin, LinearMap.det_toLin']
  have h_det_ne : (P_B * M.map σ).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hPB hM_det
  have hF_det : F.det ≠ 0 := by
    intro h0
    have h0' : LinearMap.det (F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) = 0 := h0
    rw [h0', zero_mul] at h_detF
    exact h_det_ne h_detF.symm
  let Fe : (ι → ℂ) ≃L[ℂ] (ι → ℂ) := F.toContinuousLinearEquivOfDetNeZero hF_det
  have hFe (v : ι → ℂ) : Fe v = F v := rfl
  -- the lattice `Λ' = F Λ_A` inside `Λ_B`
  let Λ' : Submodule ℤ (ι → ℂ) :=
    Λ_A.comap ((Fe.symm : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)).restrictScalars ℤ)
  have hΛ' (w : ι → ℂ) : w ∈ Λ' ↔ Fe.symm w ∈ Λ_A := Iff.rfl
  have hle : Λ'.toAddSubgroup ≤ Λ_B.toAddSubgroup := by
    intro w hw
    have h1 : e_A (Fe.symm w) = 0 := (h_kerA _).2 ((hΛ' w).1 hw)
    have h2 : e_B (Fe (Fe.symm w)) = 0 := by
      rw [hFe, hF', h1]
      exact map_zero _
    rw [Fe.apply_symm_apply] at h2
    exact (h_kerB w).1 h2
  have : Countable Λ_B := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have : Countable Λ_B.toAddSubgroup := ‹Countable Λ_B›
  have : Countable Λ' :=
    Function.Injective.countable (f := fun w : Λ' ↦ (⟨w.1, hle w.2⟩ : Λ_B))
      fun a b hab ↦ by
        have h1 : (a : ι → ℂ) = b := congrArg (fun w : Λ_B ↦ (w : ι → ℂ)) hab
        exact Subtype.ext h1
  -- a fundamental domain of `Λ'`
  let e : Λ_A.toAddSubgroup → Λ'.toAddSubgroup := fun g ↦
    ⟨Fe g, (hΛ' _).2 (by simp)⟩
  have he : Function.Bijective e := by
    refine ⟨fun a b hab ↦ ?_, fun b ↦ ⟨⟨Fe.symm b, (hΛ' _).1 b.2⟩, ?_⟩⟩
    · have := congrArg Subtype.val hab
      exact Subtype.ext (Fe.injective this)
    · exact Subtype.ext (Fe.apply_symm_apply _)
  have hD' : IsAddFundamentalDomain Λ'.toAddSubgroup (Fe.symm ⁻¹' D_A) volume :=
    h_fundA.preimage_of_equiv (quasiMeasurePreserving_complexEquiv Fe.symm) he fun g x ↦ by
      change Fe.symm ((Fe (g : ι → ℂ)) + x) = (g : ι → ℂ) + Fe.symm x
      rw [map_add, Fe.symm_apply_apply]
  have h_vol := volume_eq_of_comap_lattice Fe.symm hΛ' h_fundA hD'
  -- the volumes are finite and non-zero
  have h_g_pos (κ : ℝ) (hκ : 0 < κ) {v : ℝ} (hv : 0 ≤ v)
      (h : κ ^ Fintype.card ι = Real.pi ^ Fintype.card ι / v) : 0 < v := by
    rcases hv.eq_or_lt with h0 | h0
    · rw [← h0, div_zero] at h
      exact absurd h (pow_pos hκ _).ne'
    · exact h0
  have hvA : 0 < (volume D_A).toReal := h_g_pos κ_A hκA ENNReal.toReal_nonneg h_κA
  have hvB : 0 < (volume D_B).toReal := h_g_pos κ_B hκB ENNReal.toReal_nonneg h_κB
  have h_detFe : LinearMap.det (Fe.symm : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) *
      LinearMap.det (F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) = 1 := by
    rw [← LinearMap.det_comp]
    have : (Fe.symm : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) ∘ₗ (F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) = LinearMap.id :=
      LinearMap.ext fun x ↦ Fe.symm_apply_apply x
    rw [this, LinearMap.det_id]
  have h_nF : Complex.normSq (LinearMap.det (Fe.symm : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))) *
      Complex.normSq (LinearMap.det (F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))) = 1 := by
    rw [← map_mul, h_detFe, map_one]
  have h_nF_pos : 0 < Complex.normSq (LinearMap.det (F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))) :=
    Complex.normSq_pos.2 hF_det
  have h_vol' : (volume (Fe.symm ⁻¹' D_A)).toReal =
      Complex.normSq (LinearMap.det (F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))) * (volume D_A).toReal := by
    rw [h_vol, eq_inv_of_mul_eq_one_left h_nF, inv_inv]
  have hvD' : 0 < (volume (Fe.symm ⁻¹' D_A)).toReal := by
    rw [h_vol']
    exact mul_pos h_nF_pos hvA
  have h_fin : volume (Fe.symm ⁻¹' D_A) ≠ ⊤ := fun h ↦ by
    rw [h, ENNReal.toReal_top] at hvD'
    exact lt_irrefl _ hvD'
  have h_pos : volume D_B ≠ 0 := fun h ↦ by
    rw [h, ENNReal.toReal_zero] at hvB
    exact lt_irrefl _ hvB
  -- the index
  obtain ⟨h_idx_ne, h_idx⟩ :=
    New.Colmez.measure_fundamentalDomain_eq_relIndex_mul hle hD' h_fundB h_fin h_pos
  have h_card := card_ker_eq_relIndex_of_transport Θ h_kerA h_surjA h_kerB Fe hF' hΛ'
  rw [h_card]
  refine ⟨h_idx_ne, ?_⟩
  have h_idx' : (volume (Fe.symm ⁻¹' D_A)).toReal =
      (Λ'.toAddSubgroup.relIndex Λ_B.toAddSubgroup : ℝ) * (volume D_B).toReal := by
    rw [h_idx, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  -- conclusion
  have h_sq (x : ℂ) : star x * x = ((Complex.normSq x : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  rw [h_sq, h_sq, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, h_κA, h_κB, ← h_detF, map_mul]
  congr 1
  rw [h_vol'] at h_idx'
  field_simp
  linear_combination Complex.normSq P_A.det * h_idx'

/-- **The isogeny formula for the Faltings height.** Let `f : A ⟶ B` be an additive morphism of
commutative group schemes over `Spec 𝓞 K`, each smooth of some relative dimension, with charts
`z`, `z'` at the origins of the generic fibres in which the tangent map `M_f` of `f` is bijective.
If `x_A`, `x_B` are Faltings heights of `A`, `B` computed in these charts, then
`x_B − x_A = (½ Σ_σ log #ker(f_σ) − log [L_B : M_f L_A]) / [K : ℚ]`, where `ker(f_σ)` is the kernel of
`f` on the points over the complex base at `σ` and `L_A`, `L_B` are the Lie lattices. -/
theorem IsFaltingsHeight.sub_eq_of_transport (hΘ : IsTangentTransport z z' Θ Tm) {d d' : ℕ}
    (hsmA : SmoothOfRelativeDimension d A.hom)
    (hsmB : SmoothOfRelativeDimension d' B.hom) (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m')
    (hT : Function.Bijective Tm) {x_A x_B : ℝ}
    (hA : IsFaltingsHeight A z x_A) (hB : IsFaltingsHeight B z' x_B) :
    x_B - x_A =
      ((1 / 2) * ∑ σ : K →+* ℂ,
          Real.log (Nat.card (Θ σ).ker) -
        Real.log (((lieLattice A z).map
          (Tm.restrictScalars (𝓞 K))).toAddSubgroup.relIndex
            (lieLattice B z').toAddSubgroup)) / Module.finrank ℚ K := by
  obtain ⟨P_A, hPA, κ_A, hκA, hperA, rfl⟩ := hA
  obtain ⟨P_B, hPB, κ_B, hκB, hperB, rfl⟩ := hB
  simp only [faltingsHeightInChart]
  let T : (ι → K) ≃ₗ[K] (ι → K) := LinearEquiv.ofBijective _ hT
  have hLA_fg : (lieLattice A z).FG := lieLattice_fg (O := O) hsmA hz
  have hLB_fg : (lieLattice B z').FG := lieLattice_fg (O := O) hsmB hz'
  have hfullA : ∀ {r : ℕ} (v : Fin r → ι → K), IsFrame K (lieLattice A z) v →
      r = Fintype.card ι :=
    fun v hv ↦ card_eq_of_isFrame_lieLattice_of_smooth (O := O) hsmA hz v hv
  -- the archimedean comparison at every embedding
  have h_arch (σ : K →+* ℂ) := isPeriodDatum_det_transport (O := O) hΘ hz' hT (hPB σ)
    (hκA σ) (hκB σ) (hperA σ) (hperB σ)
  have hN_pos (σ : K →+* ℂ) :
      (0 : ℝ) < (Nat.card (Θ σ).ker : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (h_arch σ).1)
  have hP' (σ : K →+* ℂ) : (P_B σ * (LinearMap.toMatrix'
      (T : (ι → K) →ₗ[K] (ι → K))).map σ).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (hPB σ) (det_map_toMatrix'_ne_zero hT σ)
  -- the three steps on the degree
  have h3 := deg_ofPeriods_of_det_mul hPA hP' hκA hκB
    (fun σ ↦ (Nat.card (Θ σ).ker : ℝ)) hN_pos
    (fun σ ↦ (h_arch σ).2) hLA_fg hfullA
  have h2 := deg_ofPeriods_mul_map P_B hPB κ_B hκB T hP' hLA_fg
  have hle : (lieLattice A z).map ((T : (ι → K) →ₗ[K] (ι → K)).restrictScalars (𝓞 K)) ≤
      lieLattice B z' := hΘ.lie
  have hspan : (lieLattice B z' : Set (ι → K)) ⊆ Submodule.span K
      ((lieLattice A z).map ((T : (ι → K) →ₗ[K] (ι → K)).restrictScalars (𝓞 K)) :
        Set (ι → K)) := by
    obtain ⟨v, hv⟩ := exists_isFrame (lieLattice A z) hLA_fg
    have hr := hfullA v hv
    have h_top : Submodule.span K (Set.range v) = ⊤ :=
      hv.2.1.span_eq_top_of_card_eq_finrank' (by
        rw [Fintype.card_fin, hr, Module.finrank_fintype_fun_eq_card])
    have h_top' : Submodule.span K (Set.range ((T : (ι → K) →ₗ[K] (ι → K)) ∘ v)) = ⊤ := by
      rw [Set.range_comp, ← Submodule.map_span, h_top, Submodule.map_top]
      exact LinearMap.range_eq_top.2 T.surjective
    have h_le : Submodule.span K (Set.range ((T : (ι → K) →ₗ[K] (ι → K)) ∘ v)) ≤ Submodule.span K
        ((lieLattice A z).map ((T : (ι → K) →ₗ[K] (ι → K)).restrictScalars (𝓞 K)) :
          Set (ι → K)) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨v i, hv.1 i, rfl⟩
    intro x _
    exact h_le (h_top' ▸ Submodule.mem_top)
  have h1 := deg_of_le (HermFam.ofPeriods P_B hPB κ_B hκB) (hLA_fg.map _) hLB_fg hle hspan
  have h_key : deg (HermFam.ofPeriods P_B hPB κ_B hκB) (lieLattice B z') =
      deg (HermFam.ofPeriods P_A hPA κ_A hκA) (lieLattice A z) -
        (∑ σ : K →+* ℂ,
          Real.log (Nat.card (Θ σ).ker)) /
            (2 * Module.finrank ℚ K) +
        Real.log (((lieLattice A z).map
          ((T : (ι → K) →ₗ[K] (ι → K)).restrictScalars (𝓞 K))).toAddSubgroup.relIndex
            (lieLattice B z').toAddSubgroup) / Module.finrank ℚ K := by
    linarith [h1, h2, h3]
  rw [h_key]
  have h_n : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  change _ = ((1 / 2) * ∑ σ : K →+* ℂ,
      Real.log (Nat.card (Θ σ).ker) -
    Real.log (((lieLattice A z).map
      ((T : (ι → K) →ₗ[K] (ι → K)).restrictScalars (𝓞 K))).toAddSubgroup.relIndex
        (lieLattice B z').toAddSubgroup)) / Module.finrank ℚ K
  field_simp
  ring

end New.Arakelov
