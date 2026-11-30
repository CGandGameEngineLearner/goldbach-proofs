import New.Derivatives.Vacuum.YuanZhangStageIndex

/-!
# The marked determinant identity from period data at every embedding

The form of the height bridge that can hold over every totally real field (erh-31, check record
92): the hypotheses on the complex fibres are **period data, one at each embedding**

> `∀ σ : L →+* ℂ, IsPeriodDatum A_s z σ (diagonal (t σ)) 1`,

not one fixed period lattice `realLattice (P.E s) Unit` for all `σ` (which forces the stage field
to be Galois over `ℚ`, so that the theorems with the hypothesis `hlat` hold vacuously off `ℚ`).
At `σ` the datum comes from the conjugate fibre with the lattice of the conjugate Weil datum
(`New.Arakelov.isPeriodDatum_diagonal_one_of_realLattice` for that CM field and
`IsPeriodDatum.reindex`); the covolume `π^g`, hence `κ = 1`, holds for every CM field with a
Weil datum (`New.covolume_realLattice`).

`ERH.MarkedCotangent.detHeight_of_cmVariety_eigenChart_periodData_and_cyclicLie`: for an
integral abelian-scheme model `A_s` of the physical CM variety `P.cmVariety s` over `𝓞 L`, with
the action of `𝓞 (P.E s)` and an eigen-chart `z` (characters `emb τ`), a diagonal period datum
with `κ = 1` at every embedding, coordinate vectors generating the integral eigenlines (`h_eig`,
supplied after a finite extension by `ERH.exists_primitive_chart`), the Lie lattice cyclic modulo
every maximal ideal (`h_cyc`), and an additive isomorphism of complex iterated products
(node (S)):

> `∑_τ mean_σ log ‖t σ τ‖² = 2 [P.E s : P.F] · M.height Φ_vac + stageDiscrCorrection P s`.

Every step is an integrated theorem: stability of the Lie lattice under the action
(`lieLattice_mulVec_mem`), the index of the eigenlines (`h_idx_of_cyclic_lieLattice`), and
`detHeight_of_cmVariety_and_complex_stableProductIso`.
-/

noncomputable section

namespace ERH.MarkedCotangent

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Arakelov

/-- **The marked determinant identity from period data at every embedding** (no fixed period
lattice). -/
theorem detHeight_of_cmVariety_eigenChart_periodData_and_cyclicLie
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : P.Φ s → (P.E s →+* L)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {A_s : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A_s]
    (e_cm : P.cmVariety s ≅ (Over.pullback (complexBase L.val.toRingHom)).obj A_s)
    [IsAdditive e_cm.hom]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    {m_pow : ℕ} (hm_pow : 0 < m_pow)
    (ε : iterProd (P.cmVariety s) (m_pow - 1) ≅
      iterProd ((Over.pullback (complexBase (M.embK P.vacuumBottomCMType))).obj
        (M.A P.vacuumBottomCMType)) (Module.finrank P.F (P.E s) * m_pow - 1))
    [IsAdditive ε.hom]
    (hMod : ModuleObj (𝓞 (P.E s)) A_s)
    {V : A_s.left.Opens} {z : P.Φ s → Γ(A_s.left, V)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of L)}
    (hz : letI := hMod; IsLieChart A_s (genericBase L) V z m)
    (hm : ∀ a : 𝓞 (P.E s), m a = Matrix.diagonal (fun τ : P.Φ s ↦ emb τ (a : P.E s)))
    {t : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ} (ht : ∀ σ τ, t σ τ ≠ 0)
    (h_per : ∀ σ : L →+* ℂ,
      IsPeriodDatum A_s z σ (Matrix.diagonal (t (RingHom.equivRatAlgHom L ℂ σ))) 1)
    (h_eig : ∀ (τ : P.Φ s) (c : L),
      c • (Pi.single τ 1 : P.Φ s → L) ∈ lieLattice A_s z ↔ IsIntegral ℤ c)
    (h_cyc : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → ∃ v ∈ lieLattice A_s z,
      lieLattice A_s z ≤ Submodule.span (𝓞 L)
        (Set.range fun a : 𝓞 (P.E s) ↦ fun τ ↦ emb τ a * v τ) ⊔ Q • lieLattice A_s z) :
    ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun σ ↦ Real.log (‖t σ τ‖ ^ 2)) =
      2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
        stageDiscrCorrection P s := by
  -- the Lie lattice is stable under the action
  have h_stable : ∀ (a : 𝓞 (P.E s)) (x : P.Φ s → L), x ∈ lieLattice A_s z →
      (fun τ ↦ emb τ a * x τ) ∈ lieLattice A_s z := by
    intro a x hx
    have hmem := by
      let := hMod
      exact lieLattice_mulVec_mem hz a hx
    rw [hm a] at hmem
    convert hmem using 1
    funext τ
    exact (Matrix.mulVec_diagonal (fun τ' ↦ emb τ' (a : P.E s)) x τ).symm
  -- the coordinate vectors generate the eigenlines
  have h_eig' : ∀ (τ : P.Φ s) (y : L),
      Pi.single τ y ∈ lieLattice A_s z ↔ y ∈ (algebraMap (𝓞 L) L).range := by
    intro τ y
    have h1 : (Pi.single τ y : P.Φ s → L) = y • (Pi.single τ 1 : P.Φ s → L) := by
      funext τ'
      by_cases h : τ' = τ
      · subst h
        simp
      · simp [Pi.single_eq_of_ne h]
    rw [h1, h_eig τ y]
    exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ RingOfIntegers.isIntegral_coe r⟩
  let : ModuleObj ℤ A_s := New.instModuleObjInt
  have hw : IsLieChart A_s (genericBase L) V z (fun n : ℤ ↦ m (n : 𝓞 (P.E s))) :=
    hz.restrictInt hMod
  have h_fg : (lieLattice A_s z).FG := lieLattice_fg hsm hw
  have h_int : ∀ τ : P.Φ s, (Pi.single τ 1 : P.Φ s → L) ∈ lieLattice A_s z := fun τ ↦ by
    have h1 := (h_eig τ 1).2 isIntegral_one
    rwa [one_smul] at h1
  have h_idx := h_idx_of_cyclic_lieLattice P s emb hemb (lieLattice A_s z) h_fg h_stable h_cyc
    h_eig'
  exact detHeight_of_cmVariety_and_complex_stableProductIso P s M
    (fun σ τ ↦ Real.log (‖t σ τ‖ ^ 2)) e_cm hsm hw ht (fun _ _ ↦ rfl) h_per h_int h_idx hm_pow ε

end ERH.MarkedCotangent
