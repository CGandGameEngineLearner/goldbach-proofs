import New.Derivatives.Vacuum.YuanZhangStageCyclicIndex
import Lib.CM.Colmez.LieLatticeFibre

/-!
# Raynaud's rows at a geometric point give `HasSeparatingRowsAt` for the Lie lattice

Let `A` be a commutative group scheme over `Spec 𝓞 L`, smooth of relative dimension `n`, with an
action of `𝓞 E`, and `z` an eigen-chart at the origin of its generic fibre: the Lie matrices are
`m a = diagonal (emb i a)` for embeddings `emb i : E → L`. Let `Q` be a maximal ideal of `𝓞 L`
containing the prime `p`, `Ω` a field with `ρΩ : 𝓞 L → Ω` of kernel `Q`, and `z'` a chart of `A`
at the origin over `Spec Ω` with Lie matrices `M a`.

`hasSeparatingRowsAt_lieLattice`: if for every prime `w ∣ p` of `𝓞 E` there are rows over `Ω`
that separate the vectors killed by the `M b`, `b ∈ w`, and are eigen-rows of one `M a₀` there
with pairwise distinct eigenvalues, then the Lie lattice of `A` in the chart `z` has
`ERH.MarkedCotangent.HasSeparatingRowsAt` at `Q`. The comparison map is
`New.Arakelov.exists_fibre_comparison`; nothing else is assumed about the Lie lattice.

`h_cyc_lieLattice_of_rows`: hence the Lie lattice is cyclic over `𝓞 E ⊗ 𝓞 L` modulo `Q`.
-/

noncomputable section

namespace ERH.MarkedCotangent

open New New.Colmez New.Arakelov NumberField Matrix CategoryTheory AlgebraicGeometry CommRingCat

variable {E L ι : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Fintype ι]
  [DecidableEq ι] {A : Over (Spec (of (𝓞 L)))} [AddObj A] [ModuleObj (𝓞 E) A]
  {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : 𝓞 E → Matrix ι ι (of L)}

/-- **Raynaud's rows at a geometric point give `HasSeparatingRowsAt` for the Lie lattice.** -/
theorem hasSeparatingRowsAt_lieLattice {n : ℕ} (hsm : SmoothOfRelativeDimension n A.hom)
    (emb : ι → E →+* L) (hz : IsLieChart A (genericBase L) V z m)
    (hm : ∀ a : 𝓞 E, m a = Matrix.diagonal fun i ↦ (emb i a : L))
    (h_stable : ∀ (a : 𝓞 E) (x : ι → L), x ∈ lieLattice A z →
      (fun i ↦ emb i a * x i) ∈ lieLattice A z)
    (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal] (p : ℕ) [hp : Fact p.Prime] (hpQ : (p : 𝓞 L) ∈ Q)
    {Ω : Type} [Field Ω] (ρΩ : 𝓞 L →+* Ω) (hker : RingHom.ker ρΩ = Q)
    {ι' : Type} [Fintype ι'] {U : A.left.Opens} {z' : ι' → Γ(A.left, U)}
    {M : 𝓞 E → Matrix ι' ι' (of Ω)} (hz' : IsLieChart A (Spec.map (ofHom ρΩ)) U z' M)
    (h_ray : ∀ w ∈ finPlacesAbove E p, ∃ (J : Type) (G : J → ι' → Ω) (μ : J → Ω) (a₀ : 𝓞 E),
      Function.Injective μ ∧
      (∀ (j : J) (v : ι' → Ω), (∀ b ∈ w.asIdeal, (M b).mulVec v = 0) →
        G j ⬝ᵥ ((M a₀).mulVec v) = μ j * (G j ⬝ᵥ v)) ∧
      ∀ v : ι' → Ω, (∀ b ∈ w.asIdeal, (M b).mulVec v = 0) → (∀ j, G j ⬝ᵥ v = 0) → v = 0) :
    HasSeparatingRowsAt emb (lieLattice A z) h_stable Q := by
  classical
  obtain ⟨θ, hθ_equiv, hθ_pair⟩ := exists_fibre_comparison hsm Q hz ρΩ hker hz'
  -- the residue field maps to `Ω`
  let φ : 𝓞 L ⧸ Q →+* Ω := Ideal.Quotient.lift Q ρΩ fun a ha ↦ by
    rw [← hker] at ha
    exact ha
  have hφ (r : 𝓞 L) : φ (Ideal.Quotient.mk Q r) = ρΩ r := rfl
  -- `θ` vanishes on `Q • ⊤`
  have h_le : (Q • ⊤ : Submodule (𝓞 L) (lieLattice A z)) ≤ LinearMap.ker θ := by
    refine Submodule.smul_le.2 fun q hq x _ ↦ ?_
    have hq0 : ρΩ q = 0 := by
      rw [← RingHom.mem_ker, hker]
      exact hq
    rw [LinearMap.mem_ker, map_smulₛₗ, hq0, zero_smul]
  let θ₀ : (lieLattice A z ⧸ (Q • ⊤ : Submodule (𝓞 L) (lieLattice A z))) →ₛₗ[ρΩ] (ι' → Ω) :=
    Submodule.liftQ _ θ h_le
  have hθ₀ (x : lieLattice A z) : θ₀ (Submodule.Quotient.mk x) = θ x := rfl
  let θ' : (lieLattice A z ⧸ (Q • ⊤ : Submodule (𝓞 L) (lieLattice A z))) →ₛₗ[φ] (ι' → Ω) :=
    { toFun := θ₀
      map_add' := map_add θ₀
      map_smul' := fun r x ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rw [Module.Quotient.mk_smul_mk, hθ₀, hθ₀, map_smulₛₗ, hφ] }
  have hθ' (x : lieLattice A z) : θ' (Submodule.Quotient.mk x) = θ x := rfl
  refine ⟨p, hp, Ω, ι', inferInstance, inferInstance, φ, θ', M, hpQ, fun a v ↦ ?_, fun b hb ↦ ?_,
    h_ray⟩
  · -- equivariance
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    change θ' (Submodule.Quotient.mk (latticeAction (fun i ↦ ringOfIntegersMap (emb i))
      (lieLattice A z) h_stable a x)) = (M a).mulVec (θ' (Submodule.Quotient.mk x))
    rw [hθ', hθ']
    have h_coord : (latticeAction (fun i ↦ ringOfIntegersMap (emb i)) (lieLattice A z) h_stable a
        x).1 = (m a).mulVec x.1 := by
      funext i
      change (emb i a : L) * x.1 i = _
      rw [hm a, Matrix.mulVec_diagonal]
    have hac : (m a).mulVec x.1 ∈ lieLattice A z := h_coord ▸ Subtype.property _
    have h_eq : latticeAction (fun i ↦ ringOfIntegersMap (emb i)) (lieLattice A z) h_stable a x =
        ⟨_, hac⟩ := Subtype.ext h_coord
    rw [h_eq]
    exact hθ_equiv a x hac
  · -- independent pairs stay independent
    have hb_eq : b = ![b 0, b 1] := by
      funext i
      fin_cases i <;> rfl
    have h_comp : θ' ∘ b = ![θ' (b 0), θ' (b 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [hb_eq] at hb
    rw [h_comp, LinearIndependent.pair_iff]
    intro s t hst
    by_contra h_ne
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (b 0)
    obtain ⟨x', hx'⟩ := Submodule.Quotient.mk_surjective _ (b 1)
    rw [← hx, ← hx', hθ', hθ'] at hst
    have h_ne' : s ≠ 0 ∨ t ≠ 0 := by
      by_contra h
      push Not at h
      exact h_ne h
    obtain ⟨c, c', hcc, h_mem⟩ := hθ_pair x x' s t hst h_ne'
    -- the combination vanishes in the quotient
    have h_mem' : c • x + c' • x' ∈ (Q • ⊤ : Submodule (𝓞 L) (lieLattice A z)) := by
      have h_map : (Q • lieLattice A z : Submodule (𝓞 L) (ι → L)) =
          (Q • ⊤ : Submodule (𝓞 L) (lieLattice A z)).map (lieLattice A z).subtype := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
      rw [h_map] at h_mem
      obtain ⟨y, hy, hy'⟩ := h_mem
      have h_y : y = c • x + c' • x' := Subtype.ext hy'
      rw [← h_y]
      exact hy
    have h_zero : Ideal.Quotient.mk Q c • b 0 + Ideal.Quotient.mk Q c' • b 1 = 0 := by
      rw [← hx, ← hx', Module.Quotient.mk_smul_mk, Module.Quotient.mk_smul_mk,
        ← Submodule.Quotient.mk_add]
      exact (Submodule.Quotient.mk_eq_zero _).2 h_mem'
    obtain ⟨h1, h2⟩ := (LinearIndependent.pair_iff.1 hb) _ _ h_zero
    rcases hcc with h | h
    · exact h (Ideal.Quotient.eq_zero_iff_mem.1 h1)
    · exact h (Ideal.Quotient.eq_zero_iff_mem.1 h2)

/-- **The Lie lattice is cyclic modulo `Q` over `𝓞 E ⊗ 𝓞 L`**, from Raynaud's rows at a geometric
point over `Q`. -/
theorem h_cyc_lieLattice_of_rows {n : ℕ} (hsm : SmoothOfRelativeDimension n A.hom)
    (emb : ι → E →+* L) (hz : IsLieChart A (genericBase L) V z m)
    (hm : ∀ a : 𝓞 E, m a = Matrix.diagonal fun i ↦ (emb i a : L))
    (h_stable : ∀ (a : 𝓞 E) (x : ι → L), x ∈ lieLattice A z →
      (fun i ↦ emb i a * x i) ∈ lieLattice A z)
    (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal] (p : ℕ) [hp : Fact p.Prime] (hpQ : (p : 𝓞 L) ∈ Q)
    {Ω : Type} [Field Ω] (ρΩ : 𝓞 L →+* Ω) (hker : RingHom.ker ρΩ = Q)
    {ι' : Type} [Fintype ι'] {U : A.left.Opens} {z' : ι' → Γ(A.left, U)}
    {M : 𝓞 E → Matrix ι' ι' (of Ω)} (hz' : IsLieChart A (Spec.map (ofHom ρΩ)) U z' M)
    (h_ray : ∀ w ∈ finPlacesAbove E p, ∃ (J : Type) (G : J → ι' → Ω) (μ : J → Ω) (a₀ : 𝓞 E),
      Function.Injective μ ∧
      (∀ (j : J) (v : ι' → Ω), (∀ b ∈ w.asIdeal, (M b).mulVec v = 0) →
        G j ⬝ᵥ ((M a₀).mulVec v) = μ j * (G j ⬝ᵥ v)) ∧
      ∀ v : ι' → Ω, (∀ b ∈ w.asIdeal, (M b).mulVec v = 0) → (∀ j, G j ⬝ᵥ v = 0) → v = 0) :
    ∃ v ∈ lieLattice A z, lieLattice A z ≤
      Submodule.span (𝓞 L) (Set.range fun a : 𝓞 E ↦ fun i ↦ emb i a * v i) ⊔
        Q • lieLattice A z :=
  (hasSeparatingRowsAt_lieLattice hsm emb hz hm h_stable Q p hpQ ρΩ hker hz' h_ray).exists_generator
    hQ (lieLattice_fg hsm hz)

end ERH.MarkedCotangent
