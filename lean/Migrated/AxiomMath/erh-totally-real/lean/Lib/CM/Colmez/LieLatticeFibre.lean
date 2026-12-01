import Lib.CM.Colmez.LieLatticeLocal
import Lib.CM.Colmez.ChartChangeAt

/-!
# The reduction of the Lie lattice and the tangent space of a geometric fibre

Let `A` be a commutative group scheme over `Spec 𝓞 K`, smooth of relative dimension `n`, with an
action of a ring `O`, `z` a chart at the origin of its generic fibre with matrices `m a`, and `Q`
a maximal ideal of `𝓞 K`. Let `Ω` be a field with a homomorphism `ρΩ : 𝓞 K → Ω` of kernel `Q`,
and `z'` a chart of `A` at the origin over the point `Spec Ω → Spec 𝓞 K`, with matrices `M a`
(`New.IsLieChart A (Spec.map (ofHom ρΩ)) U z' M`).

`exists_fibre_comparison`: there is a `ρΩ`-semilinear map `θ : lieLattice A z → Ω^ι'` — the
coordinates in the chart `z'` of the reduction of an integral tangent vector — such that

* `θ (m a · c) = M a · θ c`;
* if `s θ c + t θ c' = 0` with `(s, t) ≠ 0` in `Ω`, then `b c + b' c' ∈ Q • lieLattice` for some
  `b, b' ∈ 𝓞 K` not both in `Q`.

So `lieLattice ⧸ Q • lieLattice` is compared with the tangent space of the fibre over `Ω`, in any
chart, equivariantly and keeping independent pairs independent: `Lie(A) ⊗ Ω ≅ Lie(A_Ω)`, in the
form asked by `ERH.MarkedCotangent.HasSeparatingRowsAt`.

Proof: a chart over the local ring at `Q` valid over all its algebras (`exists_local_chart`);
the Lie lattice has coordinates in the local ring there; the reduction is injective modulo `Q`
by spreading out (`mem_smul_lieLattice_of_coords_mem_maximalIdeal`); the change of chart over
`Ω` (`chartChangeEquivAt`) is linear and equivariant.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField IsLocalRing

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {O : Type} [Ring O] [ModuleObj O A]
  {ι : Type} [Fintype ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of K)}

/-- **The reduction of the Lie lattice in a chart of a geometric fibre.** -/
theorem exists_fibre_comparison {n : ℕ} (hsm : SmoothOfRelativeDimension n A.hom)
    (Q : Ideal (𝓞 K)) [hQ : Q.IsMaximal] (hz : IsLieChart A (genericBase K) V z m)
    {Ω : Type} [Field Ω] (ρΩ : 𝓞 K →+* Ω) (hker : RingHom.ker ρΩ = Q)
    {ι' : Type} [Fintype ι'] {U : A.left.Opens} {z' : ι' → Γ(A.left, U)}
    {M : O → Matrix ι' ι' (of Ω)} (hz' : IsLieChart A (Spec.map (ofHom ρΩ)) U z' M) :
    ∃ θ : lieLattice A z →ₛₗ[ρΩ] (ι' → Ω),
      (∀ (a : O) (c : lieLattice A z) (hac : (m a).mulVec c.1 ∈ lieLattice A z),
        θ ⟨_, hac⟩ = (M a).mulVec (θ c)) ∧
      ∀ (c c' : lieLattice A z) (s t : Ω), s • θ c + t • θ c' = 0 → (s ≠ 0 ∨ t ≠ 0) →
        ∃ b b' : 𝓞 K, (b ∉ Q ∨ b' ∉ Q) ∧ b • c.1 + b' • c'.1 ∈ Q • lieLattice A z := by
  classical
  obtain ⟨g₀, W₀, w₀, mB, hg₀, hW, h0⟩ := exists_local_chart (O := O) hsm Q
  have hwK : IsLieChart A (genericBase K) W₀ w₀
      fun a : O ↦ (mB a).map (ofHom (localToField K Q)) := hW (localToField_comp_localBase Q)
  -- the local ring maps to `Ω`
  have h_unit (y : Q.primeCompl) : IsUnit (ρΩ y) := IsUnit.mk0 _ fun h ↦ y.2 (by
    have h' : (y : 𝓞 K) ∈ RingHom.ker ρΩ := h
    rw [hker] at h'
    exact h')
  let φΩ : Localization.AtPrime Q →+* Ω := IsLocalization.lift (M := Q.primeCompl) h_unit
  have hφΩ : φΩ.comp (algebraMap (𝓞 K) (Localization.AtPrime Q)) = ρΩ := IsLocalization.lift_comp _
  have hφΩ' (b : 𝓞 K) : φΩ (algebraMap (𝓞 K) (Localization.AtPrime Q) b) = ρΩ b :=
    RingHom.congr_fun hφΩ b
  have hwΩ : IsLieChart A (Spec.map (ofHom ρΩ)) W₀ w₀ fun a : O ↦ (mB a).map (ofHom φΩ) :=
    hW (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφΩ])
  have h_max (x : Localization.AtPrime Q) (hx : φΩ x = 0) :
      x ∈ maximalIdeal (Localization.AtPrime Q) := by
    by_contra h
    exact ((IsLocalRing.notMem_maximalIdeal.1 h).map φΩ).ne_zero hx
  -- the zero section over the local ring lies in the domain of the local chart
  have h0B : LandsIn (0 : Over.mk (algDualBase K (Localization.AtPrime Q)) ⟶ A).left W₀ := by
    have ht : Spec.map (ofHom (inlHom (Localization.AtPrime Q) (Localization.AtPrime Q))) ≫
        localBase K Q = algDualBase K (Localization.AtPrime Q) := by
      rw [algDualBase, intDualBase, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← CommRingCat.ofHom_comp, dualMap_comp_inlHom]
    exact (hW ht).zero_landsIn (φ := 𝟙 _) (by rw [Spec.map_id, Category.id_comp])
  -- the coordinates of the Lie lattice in the local chart lie in the local ring
  let E : (ι → K) ≃ₗ[K] (Fin n → K) := chartChangeEquiv w₀ hz hwK (genDualBase_eq K)
  have hE (v : ι → K) : E v = chartChange w₀ hz (genDualBase_eq K) v := rfl
  have h_D (c : lieLattice A z) : ∃ d : Fin n → Localization.AtPrime Q,
      ∀ k, localToField K Q (d k) = E c.1 k := by
    obtain ⟨Y, hY, hYc⟩ := (mem_lieLattice_iff A z hz).1 c.2
    have h := fun k ↦ chartChange_mem_range_of_tangent (w := w₀) (localToField K Q)
      (localToField_comp Q) h0B hz (isInfinitesimal_dualRestrict _ _ hY)
      (dualRestrict_eq_tangentOf_of_isIntegralTangent (localToField K Q) (localToField_comp Q)
        hz hY) k
    rw [hYc] at h
    choose d hd using h
    exact ⟨d, fun k ↦ (hd k).trans (hE c.1 ▸ rfl)⟩
  choose D hD using h_D
  have hinj := localToField_injective Q
  have hD_add (c c' : lieLattice A z) : D (c + c') = D c + D c' := funext fun k ↦ hinj (by
    rw [hD, Pi.add_apply, map_add, hD, hD]
    change E (c.1 + c'.1) k = _
    rw [map_add]
    rfl)
  have hD_smul (r : 𝓞 K) (c : lieLattice A z) :
      D (r • c) = algebraMap (𝓞 K) (Localization.AtPrime Q) r • D c := funext fun k ↦ hinj (by
    rw [hD, Pi.smul_apply, smul_eq_mul, map_mul, localToField_algebraMap, hD]
    change E (r • c.1) k = _
    rw [← algebraMap_smul K r c.1, map_smul]
    rfl)
  -- the change of chart over `Ω`
  have htΩ : Spec.map (𝟙 (of Ω) ≫ ofHom (inlHom Ω Ω)) ≫ Spec.map (ofHom ρΩ) =
      Spec.map (𝟙 (of Ω) ≫ ofHom (inlHom Ω Ω)) ≫ Spec.map (ofHom ρΩ) := rfl
  let β : (Fin n → Ω) ≃ₗ[Ω] (ι' → Ω) := chartChangeEquivAt z' hwΩ hz' htΩ
  have hβ (v : Fin n → Ω) : β v = chartChangeAt z' hwΩ htΩ v := rfl
  let θ : lieLattice A z →ₛₗ[ρΩ] (ι' → Ω) :=
    { toFun := fun c ↦ β fun k ↦ φΩ (D c k)
      map_add' := fun c c' ↦ by
        rw [hD_add, ← map_add]
        congr 1
        funext k
        rw [Pi.add_apply, map_add]
        rfl
      map_smul' := fun r c ↦ by
        rw [hD_smul, ← map_smul]
        congr 1
        funext k
        rw [Pi.smul_apply, smul_eq_mul, map_mul, hφΩ']
        rfl }
  have hθ (c : lieLattice A z) : θ c = β fun k ↦ φΩ (D c k) := rfl
  refine ⟨θ, fun a c hac ↦ ?_, fun c c' s t hst hne ↦ ?_⟩
  · -- equivariance
    have hK : E ((m a).mulVec c.1) =
        ((mB a).map (localToField K Q)).mulVec (E c.1) := by
      have h := chartChangeAt_mulVec w₀ hz hwK (genDualBase_eq K) a c.1
      have h' : chartChangeAt w₀ hz (genDualBase_eq K) ((m a).mulVec c.1) =
          ((mB a).map (localToField K Q)).mulVec (chartChangeAt w₀ hz (genDualBase_eq K) c.1) := by
        simpa using h
      exact h'
    have hDa : D ⟨_, hac⟩ = (mB a).mulVec (D c) := funext fun k ↦ hinj (by
      rw [hD]
      change E ((m a).mulVec c.1) k = _
      rw [hK]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, hD])
    have hΩ := chartChangeAt_mulVec z' hwΩ hz' htΩ a fun k ↦ φΩ (D c k)
    rw [hθ, hθ, hDa, hβ, hβ]
    have h_arg : (fun k ↦ φΩ ((mB a).mulVec (D c) k)) =
        (((mB a).map (ofHom φΩ)).map (𝟙 (of Ω) : of Ω ⟶ of Ω).hom).mulVec
          fun k ↦ φΩ (D c k) := by
      funext k
      simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    rw [h_arg, hΩ]
    simp
  · -- independent pairs
    have hβ0 : s • (fun k ↦ φΩ (D c k)) + t • (fun k ↦ φΩ (D c' k)) = 0 := β.injective (by
      rw [map_add, map_smul, map_smul, map_zero]
      exact hst)
    have h_rel (k : Fin n) : s * φΩ (D c k) + t * φΩ (D c' k) = 0 := congrFun hβ0 k
    -- a combination with vanishing reduction lies in `Q • lieLattice`
    have key (b b' : 𝓞 K)
        (h : ∀ k, φΩ (algebraMap (𝓞 K) (Localization.AtPrime Q) b * D c k +
          algebraMap (𝓞 K) (Localization.AtPrime Q) b' * D c' k) = 0) :
        b • c.1 + b' • c'.1 ∈ Q • lieLattice A z := by
      refine mem_smul_lieLattice_of_coords_mem_maximalIdeal hsm Q hz hwK hg₀ h0
        (Submodule.add_mem _ (Submodule.smul_mem _ b c.2) (Submodule.smul_mem _ b' c'.2))
        (fun k ↦ algebraMap (𝓞 K) (Localization.AtPrime Q) b * D c k +
          algebraMap (𝓞 K) (Localization.AtPrime Q) b' * D c' k) (fun k ↦ ?_)
        fun k ↦ h_max _ (h k)
      rw [map_add, map_mul, map_mul, localToField_algebraMap, localToField_algebraMap, hD, hD,
        ← hE, map_add, ← algebraMap_smul K b c.1, ← algebraMap_smul K b' c'.1, map_smul, map_smul]
      rfl
    by_cases hX : ∀ k, φΩ (D c k) = 0
    · refine ⟨1, 0, Or.inl ((Ideal.ne_top_iff_one Q).1 hQ.ne_top), key 1 0 fun k ↦ ?_⟩
      rw [map_one, map_zero, one_mul, zero_mul, add_zero, hX k]
    · push Not at hX
      obtain ⟨k₀, hk₀⟩ := hX
      obtain ⟨⟨a₁, s₁⟩, h₁⟩ := IsLocalization.surj Q.primeCompl (D c' k₀)
      obtain ⟨⟨a₂, s₂⟩, h₂⟩ := IsLocalization.surj Q.primeCompl (D c k₀)
      have h₁' : φΩ (D c' k₀) * ρΩ s₁ = ρΩ a₁ := by
        have h := congrArg φΩ h₁
        rwa [map_mul, hφΩ', hφΩ'] at h
      have h₂' : φΩ (D c k₀) * ρΩ s₂ = ρΩ a₂ := by
        have h := congrArg φΩ h₂
        rwa [map_mul, hφΩ', hφΩ'] at h
      have hs₁ : ρΩ s₁ ≠ 0 := (h_unit s₁).ne_zero
      have hs₂ : ρΩ s₂ ≠ 0 := (h_unit s₂).ne_zero
      refine ⟨a₁ * s₂, -(a₂ * s₁), Or.inr fun h ↦ ?_, key _ _ fun k ↦ ?_⟩
      · -- `a₂ s₁ ∉ Q`
        have h0' : ρΩ (-(a₂ * (s₁ : 𝓞 K))) = 0 := by
          rw [← RingHom.mem_ker, hker]
          exact h
        rw [map_neg, map_mul, neg_eq_zero, ← h₂'] at h0'
        exact mul_ne_zero (mul_ne_zero hk₀ hs₂) hs₁ h0'
      · -- the minors of the two reduced coordinate vectors vanish
        have h_minor : φΩ (D c' k₀) * φΩ (D c k) - φΩ (D c k₀) * φΩ (D c' k) = 0 := by
          have h1 : s * (φΩ (D c' k₀) * φΩ (D c k) - φΩ (D c k₀) * φΩ (D c' k)) = 0 := by
            linear_combination φΩ (D c' k₀) * h_rel k - φΩ (D c' k) * h_rel k₀
          have h2 : t * (φΩ (D c' k₀) * φΩ (D c k) - φΩ (D c k₀) * φΩ (D c' k)) = 0 := by
            linear_combination φΩ (D c k) * h_rel k₀ - φΩ (D c k₀) * h_rel k
          rcases hne with hs | ht
          · exact (mul_eq_zero.1 h1).resolve_left hs
          · exact (mul_eq_zero.1 h2).resolve_left ht
        simp only [map_add, map_mul, map_neg, hφΩ']
        rw [← h₁', ← h₂']
        linear_combination ρΩ s₁ * ρΩ s₂ * h_minor

end New.Arakelov
