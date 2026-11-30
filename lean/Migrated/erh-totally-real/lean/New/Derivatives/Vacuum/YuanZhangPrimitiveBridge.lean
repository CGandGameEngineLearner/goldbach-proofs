import Lib.CM.Colmez.ChartScalePeriods
import New.Colmez.ConjugateMarkedPeriods
import New.Derivatives.Vacuum.BottomCMModelConstruction
import New.Derivatives.Vacuum.EigenChartPeriodDatum
import New.Derivatives.Vacuum.IntegralCMStageCyclicLie
import New.Derivatives.Vacuum.IterProdPowObj
import New.Derivatives.Vacuum.MarkedCMScaleConstancy
import New.Derivatives.Vacuum.PhysicalCMHostTensor
import New.Derivatives.Vacuum.PrimitiveChartExists
import New.Derivatives.Vacuum.YuanZhangLieLatticeRows
import New.Derivatives.Vacuum.YuanZhangLocalBasis

/-!
# Record-92 non-vacuous primitive-chart `hμ_det` & `hμ_avg` bridge

Upgrades the Lane Heights bridge to the 100% non-vacuous form valid for **every** totally real
number field `k` (per `erh-31` check record 92 and `erh-14`'s `MarkedDeterminantOfPeriodData`):
rather than assuming a single fixed lattice `realLattice (P.E s) Unit` across all embeddings
`σ : K →+* ℂ`, it takes either:

* per-embedding diagonal period data `∀ σ : K →+* ℂ, IsPeriodDatum A_s z σ (diagonal (t_base σ)) 1`
  (`exists_primitive_detHeight_of_periodData_and_cyclicLie`,
   `exists_primitive_detHeight_of_periodData_hostVariety_and_rows`), or
* per-embedding conjugate CM-field / Weil-datum uniformisations `(E σ, WeilData (E σ), mark σ, u σ)`
  via `erh-1`'s `ERH.Colmez.periodDatum_of_conjugate_fock`
  (`exists_primitive_detHeight_of_conjugateFock_hostVariety_and_rows`,
   `exists_eigenChart_and_primitive_detHeight_of_conjugateFock_and_rows`,
   `exists_eigenChart_and_primitive_avg_of_conjugateFock_and_rows`),

while using `erh-32`'s `exists_eigenChart_isPeriodDatum` at the **single** inclusion `K.val : K →+* ℂ`
(where the complex fibre is `P.cmVariety s` with lattice `realLattice (P.E s) Unit`) to construct
the `𝓞 (P.E s)`-eigen-chart automatically from smoothness, `erh-12`'s
`exists_complex_powObj_stableProductIso` to discharge Node (S) from the host variety `A_F`,
`erh-15`'s `h_cyc_lieLattice_of_rows` to discharge `h_cyc` from geometric special-fibre Raynaud
rows, and `erh-14`'s `ERH.exists_primitive_chart` + `IsPeriodDatum.scaleChart_inv` + our
`h_cyc_baseChange`/`h_cyc_scale` to construct the finite principalising extension `L ≥ K`,
primitive eigen-chart `z'`, and explicit canonical scale table `t_prim` over every `T ≥ L`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Matrix

namespace ERH.MarkedCotangent

open New New.Colmez New.Arakelov

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private lemma lieLattice_emb_stable
    {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Over (Spec (of (𝓞 K)))} [New.AddObj A] (hMod : New.ModuleObj (𝓞 E) A)
    {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {m : 𝓞 E → Matrix ι ι (of K)}
    (hz : letI := hMod; New.IsLieChart A (genericBase K) V z m)
    (emb : ι → E →+* K) (hm : ∀ a : 𝓞 E, m a = Matrix.diagonal fun i ↦ emb i (a : E))
    (a : 𝓞 E) (x : ι → K) (hx : x ∈ lieLattice A z) :
    (fun i ↦ emb i a * x i) ∈ lieLattice A z := by
  have hmem : (m a).mulVec x ∈ lieLattice A z := by
    let := hMod
    exact New.Arakelov.lieLattice_mulVec_mem hz a hx
  have hvec : (m a).mulVec x = fun i ↦ emb i a * x i := by
    rw [hm a]
    exact funext fun i ↦ Matrix.mulVec_diagonal (fun j ↦ emb j (a : E)) x i
  rw [hvec] at hmem
  exact hmem

/-- **Record-92 non-vacuous primitive-chart `hμ_det` bridge from per-embedding diagonal period data
+ `h_cyc` over `K` + complex `powObj` stable-product iso `ε`:**
eliminates `h_eig` / `hprim` (via `ERH.exists_primitive_chart` + `IsPeriodDatum.baseChange` +
`IsPeriodDatum.scaleChart_inv`), `h_idx` (via `(L1)+(L2)` `h_idx_of_cyclic_lieLattice`),
`h_stable` (via `lieLattice_mulVec_mem`), `HasProjEmbedding` (via `hasHeight_of_iso_cmVariety`),
and `SerreTensorHeight`, with ZERO fixed-lattice assumption across embeddings. -/
theorem exists_primitive_detHeight_of_periodData_and_cyclicLie
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (emb : P.Φ s → (P.E s →+* K)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {A_s : Over (Spec (of (𝓞 K)))} [New.IsAbelianScheme A_s]
    (e_cm : P.cmVariety s ≅ (Over.pullback (complexBase K.val.toRingHom)).obj A_s)
    [New.IsAdditive e_cm.hom]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    {m_pow : ℕ} (hm_pow : 0 < m_pow)
    (ε : New.powObj (P.cmVariety s) (m_pow - 1) ≅
      New.powObj ((Over.pullback (complexBase (M.embK P.vacuumBottomCMType))).obj
        (M.A P.vacuumBottomCMType)) (Module.finrank P.F (P.E s) * m_pow - 1))
    [New.IsAdditive ε.hom]
    (hMod : New.ModuleObj (𝓞 (P.E s)) A_s)
    {V : A_s.left.Opens} {z : P.Φ s → Γ(A_s.left, V)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of K)}
    (hz : letI := hMod; New.IsLieChart A_s (genericBase K) V z m)
    (hm : ∀ a : 𝓞 (P.E s), m a = Matrix.diagonal (fun τ : P.Φ s ↦ emb τ (a : P.E s)))
    {t_base : (K →ₐ[ℚ] ℂ) → P.Φ s → ℂ} (ht_base : ∀ embK τ, t_base embK τ ≠ 0)
    (h_per_K : ∀ σ : K →+* ℂ,
      IsPeriodDatum A_s z σ (Matrix.diagonal (t_base (RingHom.equivRatAlgHom K ℂ σ))) 1)
    (h_cyc : ∀ Q_K : Ideal (𝓞 K), Q_K.IsMaximal →
      ∃ v ∈ lieLattice A_s z,
        lieLattice A_s z ≤
          Submodule.span (𝓞 K) (Set.range fun a : 𝓞 (P.E s) ↦ fun τ ↦ emb τ a * v τ) ⊔
            Q_K • lieLattice A_s z) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (hKL : K ≤ L),
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (hLT : L ≤ T),
        letI := (IntermediateField.inclusion (hKL.trans hLT)).toAlgebra
        ∀ (A_T : Over (Spec (of (𝓞 T)))) [New.AddObj A_T] (hModT : New.ModuleObj (𝓞 (P.E s)) A_T)
          (p_bc : (Over.map (intBase K T)).obj A_T ⟶ A_s),
          (letI := hMod; letI := hModT; IsGroupBaseChange (intBase K T) p_bc) →
        ∃ (β : P.Φ s → T) (V' : A_T.left.Opens) (hV : V' ≤ p_bc.left ⁻¹ᵁ V)
          (u_sc : P.Φ s → Γ(A_T.left, V')),
          let z' : P.Φ s → Γ(A_T.left, V') := scaleChart hV u_sc (pullChart p_bc z)
          let t_prim : (T →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embT τ ↦
            embT (β τ) * t_base (embT.comp (IntermediateField.inclusion (hKL.trans hLT))) τ
          (∀ τ, β τ ≠ 0) ∧
          (∀ embT τ, t_prim embT τ ≠ 0) ∧
          (letI := hModT; New.IsLieChart A_T (genericBase T) V' z'
            (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦
              (IntermediateField.inclusion (hKL.trans hLT)) (emb τ (a : P.E s)))) ∧
          (∀ σ : T →+* ℂ,
            IsPeriodDatum A_T z' σ (Matrix.diagonal (t_prim (RingHom.equivRatAlgHom T ℂ σ))) 1) ∧
          (∀ (τ : P.Φ s) (c : T), c • (Pi.single τ 1 : P.Φ s → T) ∈ lieLattice A_T z' ↔
            IsIntegral ℤ c) ∧
          ∑ τ : P.Φ s, New.avgOverComplexEmbs T (fun embT ↦ Real.log (‖t_prim embT τ‖ ^ 2)) =
            2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
              stageDiscrCorrection P s := by
  have h_serre_K :
      faltingsHeight A_s = (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType :=
    M.faltingsHeight_stage_eq_finrank_mul_of_complex_powObj_iso s K.val.toRingHom
      (M.embK P.vacuumBottomCMType) hsm e_cm
      (IsGroupBaseChange.toInt (Variety.isGroupBaseChange_counit (O := ℤ)
        (A := M.A P.vacuumBottomCMType) (complexBase (M.embK P.vacuumBottomCMType))))
      hm_pow ε
  have hAs_height : HasHeight A_s := ERH.hasHeight_of_iso_cmVariety P s K.val.toRingHom e_cm hsm
  obtain ⟨L, hNFL, hKL, hPrim⟩ := by
    let := hMod
    exact ERH.exists_primitive_chart (W := ℂ) hsm hz
  refine ⟨L, hNFL, hKL, fun T hNFT hLT ↦ ?_⟩
  let hKT : K ≤ T := hKL.trans hLT
  let := (IntermediateField.inclusion hKT).toAlgebra
  intro A_T hAddT hModT p_bc h_bc
  obtain ⟨β, V', hV, u_sc, hβ0, hu_unit, hu_const, h0, hval, hchart, hlat_sc, hprim_sc⟩ := by
    let := hMod; let := hModT
    exact hPrim T hLT A_T p_bc h_bc
  let embT_E : P.Φ s → (P.E s →+* T) := fun τ ↦ (IntermediateField.inclusion hKT).toRingHom.comp (emb τ)
  have hembT_E (τ : P.Φ s) (x : P.E s) : (embT_E τ x : ℂ) = Φ τ x := hemb τ x
  let mT : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T) :=
    fun a ↦ Matrix.diagonal fun τ ↦ embT_E τ (a : P.E s)
  have hmT_eq (a : 𝓞 (P.E s)) : (m a).map (ofHom (algebraMap K T)) = mT a := by
    rw [hm a, Matrix.diagonal_map (map_zero _)]
    rfl
  have hz' : letI := hModT; New.IsLieChart A_T (genericBase T) V'
      (scaleChart hV u_sc (pullChart p_bc z)) mT := by
    refine hchart mT fun a ↦ ?_
    rw [hmT_eq a]
    dsimp only [mT]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext τ
    exact mul_comm _ _
  have hzp : letI := hModT; New.IsLieChart A_T (genericBase T) (p_bc.left ⁻¹ᵁ V)
      (pullChart p_bc z) (fun a ↦ (m a).map (ofHom (algebraMap K T))) := by
    let := hMod; let := hModT
    exact isLieChart_pullChart h_bc hz
  let t_prim : (T →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embT τ ↦
    embT (β τ) * t_base (embT.comp (IntermediateField.inclusion hKT)) τ
  have ht_prim (embT : T →ₐ[ℚ] ℂ) (τ : P.Φ s) : t_prim embT τ ≠ 0 :=
    mul_ne_zero ((map_ne_zero embT).2 (hβ0 τ)) (ht_base _ τ)
  have h_per_T (σ : T →+* ℂ) :
      IsPeriodDatum A_T (scaleChart hV u_sc (pullChart p_bc z)) σ
        (Matrix.diagonal (t_prim (RingHom.equivRatAlgHom T ℂ σ))) 1 := by
    have h_bc_per : IsPeriodDatum A_T (pullChart p_bc z) σ
        (Matrix.diagonal (t_base (RingHom.equivRatAlgHom K ℂ (σ.comp (algebraMap K T))))) 1 := by
      let := hMod; let := hModT
      exact (h_per_K (σ.comp (algebraMap K T))).baseChange h_bc
    have h_sc_per := by
      let := hModT
      exact h_bc_per.scaleChart_inv hV hzp hu_unit hu_const h0 hval hz'
    have hmat :
        Matrix.diagonal (t_base (RingHom.equivRatAlgHom K ℂ (σ.comp (algebraMap K T)))) *
          Matrix.diagonal (fun i ↦ σ (β i)) =
        Matrix.diagonal (t_prim (RingHom.equivRatAlgHom T ℂ σ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext τ
      have hcomp : (RingHom.equivRatAlgHom T ℂ σ).comp (IntermediateField.inclusion hKT) =
          RingHom.equivRatAlgHom K ℂ (σ.comp (algebraMap K T)) := AlgHom.ext fun _ ↦ rfl
      change t_base (RingHom.equivRatAlgHom K ℂ (σ.comp (algebraMap K T))) τ * σ (β τ) =
        σ (β τ) * t_base ((RingHom.equivRatAlgHom T ℂ σ).comp
          (IntermediateField.inclusion hKT)) τ
      rw [hcomp, mul_comm]
    rw [hmat] at h_sc_per
    exact h_sc_per
  let : New.ModuleObj ℤ A_s := New.instModuleObjInt
  let : New.ModuleObj ℤ A_T := New.instModuleObjInt
  have h_bc_int : IsGroupBaseChange (intBase K T) (R := ℤ) p_bc := by
    let := hMod; let := hModT
    exact h_bc.toInt
  have hsm_T : SmoothOfRelativeDimension d A_T.hom :=
    MorphismProperty.of_isPullback h_bc_int.isPullback hsm
  have hHeight_T : faltingsHeight A_T = faltingsHeight A_s :=
    (hAs_height.baseChange h_bc_int).2
  have hw_int : New.IsLieChart A_T (genericBase T) V'
      (scaleChart hV u_sc (pullChart p_bc z))
      (fun n : ℤ ↦ mT (n : 𝓞 (P.E s))) := by
    let := hModT
    exact hz'.restrictInt hModT
  have h_fg_T : (lieLattice A_T (scaleChart hV u_sc (pullChart p_bc z))).FG :=
    lieLattice_fg hsm_T hw_int
  have h_stable_T (a : 𝓞 (P.E s)) (x : P.Φ s → T)
      (hx : x ∈ lieLattice A_T (scaleChart hV u_sc (pullChart p_bc z))) :
      (fun τ ↦ embT_E τ a * x τ) ∈ lieLattice A_T (scaleChart hV u_sc (pullChart p_bc z)) :=
    lieLattice_emb_stable hModT hz' embT_E (fun _ ↦ rfl) a x hx
  have h_cyc_pull (Q_T : Ideal (𝓞 T)) (hQT : Q_T.IsMaximal) := by
    let := hMod; let := hModT
    exact h_cyc_baseChange hKT emb hsm hz h_cyc h_bc Q_T hQT
  have h_cyc_T (Q_T : Ideal (𝓞 T)) (hQT : Q_T.IsMaximal) :=
    h_cyc_scale embT_E _ _ β hβ0 hlat_sc Q_T (h_cyc_pull Q_T hQT)
  have h_eig_T (τ : P.Φ s) (y : T) :
      Pi.single τ y ∈ lieLattice A_T (scaleChart hV u_sc (pullChart p_bc z)) ↔
        y ∈ (algebraMap (𝓞 T) T).range := by
    have hsm' : (Pi.single τ y : P.Φ s → T) = y • Pi.single τ 1 := by
      funext τ'; by_cases h : τ' = τ <;> simp [h]
    rw [hsm', hprim_sc τ y]
    exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ RingOfIntegers.isIntegral_coe r⟩
  have h_int_T (τ : P.Φ s) :
      (Pi.single τ 1 : P.Φ s → T) ∈ lieLattice A_T (scaleChart hV u_sc (pullChart p_bc z)) :=
    (h_eig_T τ 1).2 ⟨1, map_one _⟩
  have h_idx_T := h_idx_of_cyclic_lieLattice P s embT_E hembT_E _ h_fg_T h_stable_T h_cyc_T h_eig_T
  refine ⟨β, V', hV, u_sc, hβ0, ht_prim, hz', h_per_T, hprim_sc, ?_⟩
  rw [sum_avgOverComplexEmbs_log_sq_norm_eq hsm_T hw_int ht_prim h_per_T h_int_T, h_idx_T,
    hHeight_T, h_serre_K]
  ring

/-- **Record-92 non-vacuous primitive-chart `hμ_det` bridge from per-embedding period data +
host variety `A_F` + geometric special-fibre Raynaud rows (`erh-15` `YuanZhangLieLatticeRows`):**
discharges Node (S) via `PhysicalCMHostTensor.exists_complex_powObj_stableProductIso` and `h_cyc`
via `h_cyc_lieLattice_of_rows`. -/
theorem exists_primitive_detHeight_of_periodData_hostVariety_and_rows
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    {A_F : Over (Spec (of ℂ))} [New.IsAbelianScheme A_F] [New.ModuleObj (𝓞 P.F) A_F]
    {κ : Type} [Finite κ] {N : New.LineBundle A_F.left κ}
    (hN : N.IsProjEmbedding A_F.hom) (hN_par : N.picClass.ParallelogramLaw)
    (u₀ : New.Uniformisation A_F (P.vacuumBottomCMType.1 → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 P.F) (z : P.vacuumBottomCMType.1 → ℂ),
      u₀.expMap (fun σ ↦ σ.val (d : P.F) * z σ) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔
      ∃ γ : 𝓞 P.F, (fun σ : P.vacuumBottomCMType.1 ↦ σ.val (γ : P.F)) = z)
    (e_F : A_F ≅ (Over.pullback (complexBase (M.embK P.vacuumBottomCMType))).obj
      (M.A P.vacuumBottomCMType))
    [New.IsAdditive e_F.hom]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (emb : P.Φ s → (P.E s →+* K)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {A_s : Over (Spec (of (𝓞 K)))} [New.IsAbelianScheme A_s]
    (e_cm : P.cmVariety s ≅ (Over.pullback (complexBase K.val.toRingHom)).obj A_s)
    [New.IsAdditive e_cm.hom]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    (hMod : New.ModuleObj (𝓞 (P.E s)) A_s)
    {V : A_s.left.Opens} {z : P.Φ s → Γ(A_s.left, V)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of K)}
    (hz : letI := hMod; New.IsLieChart A_s (genericBase K) V z m)
    (hm : ∀ a : 𝓞 (P.E s), m a = Matrix.diagonal (fun τ : P.Φ s ↦ emb τ (a : P.E s)))
    {t_base : (K →ₐ[ℚ] ℂ) → P.Φ s → ℂ} (ht_base : ∀ embK τ, t_base embK τ ≠ 0)
    (h_per_K : ∀ σ : K →+* ℂ,
      IsPeriodDatum A_s z σ (Matrix.diagonal (t_base (RingHom.equivRatAlgHom K ℂ σ))) 1)
    (h_spec_rows : ∀ (Q : Ideal (𝓞 K)), Q.IsMaximal →
      ∃ (pQ : ℕ) (_ : Fact pQ.Prime) (Ω : Type) (_ : Field Ω) (ρΩ : 𝓞 K →+* Ω)
        (ι' : Type) (_ : Fintype ι') (U : A_s.left.Opens) (z' : ι' → Γ(A_s.left, U))
        (M_Q : 𝓞 (P.E s) → Matrix ι' ι' (of Ω)),
        (pQ : 𝓞 K) ∈ Q ∧ RingHom.ker ρΩ = Q ∧
        (letI := hMod; New.IsLieChart A_s (Spec.map (ofHom ρΩ)) U z' M_Q) ∧
        ∀ wE ∈ finPlacesAbove (P.E s) pQ,
          ∃ (J : Type) (G : J → ι' → Ω) (μ : J → Ω) (a₀ : 𝓞 (P.E s)),
            Function.Injective μ ∧
            (∀ (j : J) (v : ι' → Ω), (∀ b ∈ wE.asIdeal, (M_Q b).mulVec v = 0) →
              G j ⬝ᵥ ((M_Q a₀).mulVec v) = μ j * (G j ⬝ᵥ v)) ∧
            ∀ v : ι' → Ω, (∀ b ∈ wE.asIdeal, (M_Q b).mulVec v = 0) →
              (∀ j, G j ⬝ᵥ v = 0) → v = 0) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (hKL : K ≤ L),
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (hLT : L ≤ T),
        letI := (IntermediateField.inclusion (hKL.trans hLT)).toAlgebra
        ∀ (A_T : Over (Spec (of (𝓞 T)))) [New.AddObj A_T] (hModT : New.ModuleObj (𝓞 (P.E s)) A_T)
          (p_bc : (Over.map (intBase K T)).obj A_T ⟶ A_s),
          (letI := hMod; letI := hModT; IsGroupBaseChange (intBase K T) p_bc) →
        ∃ (β : P.Φ s → T) (V' : A_T.left.Opens) (hV : V' ≤ p_bc.left ⁻¹ᵁ V)
          (u_sc : P.Φ s → Γ(A_T.left, V')),
          let z' : P.Φ s → Γ(A_T.left, V') := scaleChart hV u_sc (pullChart p_bc z)
          let t_prim : (T →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embT τ ↦
            embT (β τ) * t_base (embT.comp (IntermediateField.inclusion (hKL.trans hLT))) τ
          (∀ τ, β τ ≠ 0) ∧
          (∀ embT τ, t_prim embT τ ≠ 0) ∧
          (letI := hModT; New.IsLieChart A_T (genericBase T) V' z'
            (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦
              (IntermediateField.inclusion (hKL.trans hLT)) (emb τ (a : P.E s)))) ∧
          (∀ σ : T →+* ℂ,
            IsPeriodDatum A_T z' σ (Matrix.diagonal (t_prim (RingHom.equivRatAlgHom T ℂ σ))) 1) ∧
          (∀ (τ : P.Φ s) (c : T), c • (Pi.single τ 1 : P.Φ s → T) ∈ lieLattice A_T z' ↔
            IsIntegral ℤ c) ∧
          ∑ τ : P.Φ s, New.avgOverComplexEmbs T (fun embT ↦ Real.log (‖t_prim embT τ‖ ^ 2)) =
            2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
              stageDiscrCorrection P s := by
  obtain ⟨e₁, he₁⟩ := P.exists_complex_powObj_stableProductIso s hN hN_par u₀ hu₀_smul hu₀_L
  obtain ⟨e₂, he₂, -⟩ :=
    New.exists_powObj_congr e_F (Module.finrank P.F (P.E s) * classNumber P.F - 1)
  have hAdd_ε : New.IsAdditive (e₁ ≪≫ e₂).hom :=
    inferInstanceAs (New.IsAdditive (e₁.hom ≫ e₂.hom))
  have h_cyc (Q : Ideal (𝓞 K)) (hQ : Q.IsMaximal) :
      ∃ v ∈ lieLattice A_s z,
        lieLattice A_s z ≤
          Submodule.span (𝓞 K) (Set.range fun a : 𝓞 (P.E s) ↦ fun τ ↦ emb τ a * v τ) ⊔
            Q • lieLattice A_s z := by
    obtain ⟨pQ, hpQ, Ω, hFΩ, ρΩ, ι', hFin', U, z', M_Q, hpQ_mem, hker, hz', h_ray⟩ :=
      h_spec_rows Q hQ
    let := hMod
    exact h_cyc_lieLattice_of_rows hsm emb hz hm (lieLattice_emb_stable hMod hz emb hm)
      Q pQ hpQ_mem ρΩ hker hz' h_ray
  exact exists_primitive_detHeight_of_periodData_and_cyclicLie P s M emb hemb e_cm hsm
    (classNumber_pos P.F) (e₁ ≪≫ e₂) hMod hz hm ht_base h_per_K h_cyc

/-- **Record-92 non-vacuous primitive-chart `hμ_det` bridge from per-embedding conjugate Fock
uniformisations (`erh-1` `periodDatum_of_conjugate_fock`) + host variety `A_F` + geometric
special-fibre Raynaud rows (`erh-15`):**
each complex fibre `B σ` carries its own CM field `E σ` and Weil datum `WeilData (E σ)`, with
ZERO `χ`, ZERO `sep`, ZERO `κ = 1`, ZERO `IsPeriodDatum`, ZERO `m_pow`, ZERO `ε`, ZERO `hprim`,
ZERO `h_cyc`, ZERO `h_idx`, ZERO `h_stable`, and ZERO `HasProjEmbedding`! -/
theorem exists_primitive_detHeight_of_conjugateFock_hostVariety_and_rows
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    {A_F : Over (Spec (of ℂ))} [New.IsAbelianScheme A_F] [New.ModuleObj (𝓞 P.F) A_F]
    {κ : Type} [Finite κ] {N : New.LineBundle A_F.left κ}
    (hN : N.IsProjEmbedding A_F.hom) (hN_par : N.picClass.ParallelogramLaw)
    (u₀ : New.Uniformisation A_F (P.vacuumBottomCMType.1 → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 P.F) (z : P.vacuumBottomCMType.1 → ℂ),
      u₀.expMap (fun σ ↦ σ.val (d : P.F) * z σ) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔
      ∃ γ : 𝓞 P.F, (fun σ : P.vacuumBottomCMType.1 ↦ σ.val (γ : P.F)) = z)
    (e_F : A_F ≅ (Over.pullback (complexBase (M.embK P.vacuumBottomCMType))).obj
      (M.A P.vacuumBottomCMType))
    [New.IsAdditive e_F.hom]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (emb : P.Φ s → (P.E s →+* K)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {A_s : Over (Spec (of (𝓞 K)))} [New.IsAbelianScheme A_s]
    (e_cm : P.cmVariety s ≅ (Over.pullback (complexBase K.val.toRingHom)).obj A_s)
    [New.IsAdditive e_cm.hom]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    (hMod : New.ModuleObj (𝓞 (P.E s)) A_s)
    {V : A_s.left.Opens} {z : P.Φ s → Γ(A_s.left, V)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of K)}
    (hz : letI := hMod; New.IsLieChart A_s (genericBase K) V z m)
    (hm : ∀ a : 𝓞 (P.E s), m a = Matrix.diagonal (fun τ : P.Φ s ↦ emb τ (a : P.E s)))
    (E_fib : (K →+* ℂ) → Type) [∀ σ, Field (E_fib σ)] [∀ σ, CMType (E_fib σ)]
    [∀ σ, WeilData (E_fib σ)]
    (B : (K →+* ℂ) → Over (Spec (of ℂ))) [∀ σ, New.AddObj (B σ)]
    (hModB : ∀ σ, New.ModuleObj (𝓞 (P.E s)) (B σ))
    (p : ∀ σ : K →+* ℂ, (Over.map (complexBase σ)).obj (B σ) ⟶ A_s)
    (hp : ∀ σ : K →+* ℂ, letI := hMod; letI := hModB σ
      New.IsGroupBaseChange (complexBase σ) (R := 𝓞 (P.E s)) (p σ))
    (u : ∀ σ : K →+* ℂ, New.Uniformisation (B σ) (InfinitePlace (E_fib σ) × Unit → ℂ))
    (hlat : ∀ σ : K →+* ℂ, (u σ).lattice = New.realLattice (E_fib σ) Unit)
    (mark : ∀ σ : K →+* ℂ, P.Φ s ≃ InfinitePlace (E_fib σ) × Unit)
    (hact : ∀ (σ : K →+* ℂ) (a : 𝓞 (P.E s)) v, letI := hModB σ
      (u σ).expMap ((Matrix.diagonal fun q ↦ σ (emb ((mark σ).symm q) (a : P.E s))).mulVec v) =
        a • (u σ).expMap v)
    (h_spec_rows : ∀ (Q : Ideal (𝓞 K)), Q.IsMaximal →
      ∃ (pQ : ℕ) (_ : Fact pQ.Prime) (Ω : Type) (_ : Field Ω) (ρΩ : 𝓞 K →+* Ω)
        (ι' : Type) (_ : Fintype ι') (U : A_s.left.Opens) (z' : ι' → Γ(A_s.left, U))
        (M_Q : 𝓞 (P.E s) → Matrix ι' ι' (of Ω)),
        (pQ : 𝓞 K) ∈ Q ∧ RingHom.ker ρΩ = Q ∧
        (letI := hMod; New.IsLieChart A_s (Spec.map (ofHom ρΩ)) U z' M_Q) ∧
        ∀ wE ∈ finPlacesAbove (P.E s) pQ,
          ∃ (J : Type) (G : J → ι' → Ω) (μ : J → Ω) (a₀ : 𝓞 (P.E s)),
            Function.Injective μ ∧
            (∀ (j : J) (v : ι' → Ω), (∀ b ∈ wE.asIdeal, (M_Q b).mulVec v = 0) →
              G j ⬝ᵥ ((M_Q a₀).mulVec v) = μ j * (G j ⬝ᵥ v)) ∧
            ∀ v : ι' → Ω, (∀ b ∈ wE.asIdeal, (M_Q b).mulVec v = 0) →
              (∀ j, G j ⬝ᵥ v = 0) → v = 0) :
    let t_base : (K →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embK τ ↦
      letI := hMod; letI := hModB embK.toRingHom
      (fderiv ℂ (fun v ↦ PointFn.ofSection (z τ) (of ℂ)
        ((fibrePointEquiv (hp embK.toRingHom) ((u embK.toRingHom).expMap v)).left))
        0 (Pi.single (mark embK.toRingHom τ) 1))⁻¹
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (hKL : K ≤ L),
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (hLT : L ≤ T),
        letI := (IntermediateField.inclusion (hKL.trans hLT)).toAlgebra
        ∀ (A_T : Over (Spec (of (𝓞 T)))) [New.AddObj A_T] (hModT : New.ModuleObj (𝓞 (P.E s)) A_T)
          (p_bc : (Over.map (intBase K T)).obj A_T ⟶ A_s),
          (letI := hMod; letI := hModT; IsGroupBaseChange (intBase K T) p_bc) →
        ∃ (β : P.Φ s → T) (V' : A_T.left.Opens) (hV : V' ≤ p_bc.left ⁻¹ᵁ V)
          (u_sc : P.Φ s → Γ(A_T.left, V')),
          let z' : P.Φ s → Γ(A_T.left, V') := scaleChart hV u_sc (pullChart p_bc z)
          let t_prim : (T →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embT τ ↦
            embT (β τ) * t_base (embT.comp (IntermediateField.inclusion (hKL.trans hLT))) τ
          (∀ τ, β τ ≠ 0) ∧
          (∀ embT τ, t_prim embT τ ≠ 0) ∧
          (letI := hModT; New.IsLieChart A_T (genericBase T) V' z'
            (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦
              (IntermediateField.inclusion (hKL.trans hLT)) (emb τ (a : P.E s)))) ∧
          (∀ σ : T →+* ℂ,
            IsPeriodDatum A_T z' σ (Matrix.diagonal (t_prim (RingHom.equivRatAlgHom T ℂ σ))) 1) ∧
          (∀ (τ : P.Φ s) (c : T), c • (Pi.single τ 1 : P.Φ s → T) ∈ lieLattice A_T z' ↔
            IsIntegral ℤ c) ∧
          ∑ τ : P.Φ s, New.avgOverComplexEmbs T (fun embT ↦ Real.log (‖t_prim embT τ‖ ^ 2)) =
            2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
              stageDiscrCorrection P s := by
  have hm_sub (σ : K →+* ℂ) (a : 𝓞 (P.E s)) :
      ((m a).submatrix (mark σ).symm (mark σ).symm).map σ =
        Matrix.diagonal fun q ↦ σ (emb ((mark σ).symm q) (a : P.E s)) := by
    ext q₁ q₂
    simp only [Matrix.map_apply, Matrix.submatrix_apply, hm a]
    by_cases h : q₁ = q₂
    · subst h; simp
    · simp [h, (mark σ).symm.injective.ne h]
  have hsep (σ : K →+* ℂ) (q₁ q₂ : InfinitePlace (E_fib σ) × Unit) (hq : q₁ ≠ q₂) :
      ∃ a : 𝓞 (P.E s), σ (emb ((mark σ).symm q₁) (a : P.E s)) ≠
        σ (emb ((mark σ).symm q₂) (a : P.E s)) := by
    have hτ : (mark σ).symm q₁ ≠ (mark σ).symm q₂ := (mark σ).symm.injective.ne hq
    obtain ⟨a, ha⟩ := New.Arakelov.pairwise_distinct_cmEmb_ringOfIntegers (Equiv.refl (P.Φ s))
      ((mark σ).symm q₁, ()) ((mark σ).symm q₂, ()) (fun h ↦ hτ (congrArg Prod.fst h))
    refine ⟨a, fun h_eq ↦ ha ?_⟩
    have h_val := congrArg (fun x : K ↦ (x : ℂ)) (σ.injective h_eq)
    simpa only [Equiv.refl_apply, hemb] using h_val
  have hcf (σ : K →+* ℂ) := by
    let := hMod; let := hModB σ
    exact ERH.Colmez.periodDatum_of_conjugate_fock hz (hp σ) (u σ) (hlat σ) (mark σ)
      (fun a q ↦ σ (emb ((mark σ).symm q) (a : P.E s))) (hm_sub σ) (hact σ) (hsep σ)
  let t_base : (K →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embK τ ↦
    letI := hMod; letI := hModB embK.toRingHom
    (fderiv ℂ (fun v ↦ PointFn.ofSection (z τ) (of ℂ)
      ((fibrePointEquiv (hp embK.toRingHom) ((u embK.toRingHom).expMap v)).left))
      0 (Pi.single (mark embK.toRingHom τ) 1))⁻¹
  have ht_base (embK : K →ₐ[ℚ] ℂ) (τ : P.Φ s) : t_base embK τ ≠ 0 :=
    (hcf embK.toRingHom).1 τ
  have h_per_K (σ : K →+* ℂ) :
      IsPeriodDatum A_s z σ (Matrix.diagonal (t_base (RingHom.equivRatAlgHom K ℂ σ))) 1 :=
    (hcf σ).2.1
  exact exists_primitive_detHeight_of_periodData_hostVariety_and_rows P s M hN hN_par u₀
    hu₀_smul hu₀_L e_F emb hemb e_cm hsm hMod hz hm ht_base h_per_K h_spec_rows

/-- **Ultimate Record-92 non-vacuous, chart-free, primitivity-free, product-iso-free, `h_idx`-free
`hμ_det` bridge on `erh-14`'s ONE geometric Faltings height `M.height P.vacuumBottomCMType`:**
1. constructs the `𝓞 (P.E s)`-eigen-chart `z_eig` automatically from smoothness via `erh-32`'s
   `exists_eigenChart_isPeriodDatum` at the SINGLE inclusion `K.val : K →+* ℂ` (where
   `P.cmVariety s` has lattice `realLattice (P.E s) Unit` — non-vacuous for every totally real `k`);
2. obtains per-embedding diagonal period data at every `σ : K →+* ℂ` from `erh-1`'s per-embedding
   conjugate CM-field / Weil-datum uniformisations `(E_fib σ, WeilData (E_fib σ), mark σ, u σ)`;
3. discharges Node (S) from the host variety `A_F` via `erh-12`'s
   `exists_complex_powObj_stableProductIso`;
4. discharges `h_cyc` from geometric special-fibre Raynaud rows via `erh-15`'s
   `h_cyc_lieLattice_of_rows`;
5. constructs the finite principalising extension `L ≥ K`, primitive eigen-chart `z'`, and explicit
   canonical scale table `t_prim` over every `T ≥ L` satisfying `hprim`, diagonal `IsPeriodDatum`,
   and exact `hμ_det`! -/
theorem exists_eigenChart_and_primitive_detHeight_of_conjugateFock_and_rows
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    {A_F : Over (Spec (of ℂ))} [New.IsAbelianScheme A_F] [New.ModuleObj (𝓞 P.F) A_F]
    {κ : Type} [Finite κ] {N : New.LineBundle A_F.left κ}
    (hN : N.IsProjEmbedding A_F.hom) (hN_par : N.picClass.ParallelogramLaw)
    (u₀ : New.Uniformisation A_F (P.vacuumBottomCMType.1 → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 P.F) (z : P.vacuumBottomCMType.1 → ℂ),
      u₀.expMap (fun σ ↦ σ.val (d : P.F) * z σ) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔
      ∃ γ : 𝓞 P.F, (fun σ : P.vacuumBottomCMType.1 ↦ σ.val (γ : P.F)) = z)
    (e_F : A_F ≅ (Over.pullback (complexBase (M.embK P.vacuumBottomCMType))).obj
      (M.A P.vacuumBottomCMType))
    [New.IsAdditive e_F.hom]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (emb : P.Φ s → (P.E s →+* K)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {A_s : Over (Spec (of (𝓞 K)))} [New.IsAbelianScheme A_s]
    (e_cm : P.cmVariety s ≅ (Over.pullback (complexBase K.val.toRingHom)).obj A_s)
    [New.IsAdditive e_cm.hom]
    (hsm : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A_s.hom)
    (hMod : New.ModuleObj (𝓞 (P.E s)) A_s)
    -- Identity-embedding uniformisation of `A_s` at `K.val : K →+* ℂ` (for `exists_eigenChart_isPeriodDatum`)
    {B₀ : Over (Spec (of ℂ))} [New.AddObj B₀] (hModB₀ : New.ModuleObj (𝓞 (P.E s)) B₀)
    {p₀ : (Over.map (complexBase K.val.toRingHom)).obj B₀ ⟶ A_s}
    (hp₀ : letI := hMod; letI := hModB₀
      New.IsGroupBaseChange (complexBase K.val.toRingHom) (R := 𝓞 (P.E s)) p₀)
    (u_id : New.Uniformisation B₀ (InfinitePlace (P.E s) × Unit → ℂ))
    (hlat_id : u_id.lattice = New.realLattice (P.E s) Unit)
    (hact_id : ∀ (a : 𝓞 (P.E s)) v, letI := hModB₀
      u_id.expMap ((Matrix.diagonal fun i ↦ Φ i.1 (a : P.E s)).mulVec v) = a • u_id.expMap v)
    -- Per-embedding conjugate CM-field / Weil-datum uniformisations at all `σ : K →+* ℂ`
    (E_fib : (K →+* ℂ) → Type) [∀ σ, Field (E_fib σ)] [∀ σ, CMType (E_fib σ)]
    [∀ σ, WeilData (E_fib σ)]
    (B : (K →+* ℂ) → Over (Spec (of ℂ))) [∀ σ, New.AddObj (B σ)]
    (hModB : ∀ σ, New.ModuleObj (𝓞 (P.E s)) (B σ))
    (p : ∀ σ : K →+* ℂ, (Over.map (complexBase σ)).obj (B σ) ⟶ A_s)
    (hp : ∀ σ : K →+* ℂ, letI := hMod; letI := hModB σ
      New.IsGroupBaseChange (complexBase σ) (R := 𝓞 (P.E s)) (p σ))
    (u : ∀ σ : K →+* ℂ, New.Uniformisation (B σ) (InfinitePlace (E_fib σ) × Unit → ℂ))
    (hlat : ∀ σ : K →+* ℂ, (u σ).lattice = New.realLattice (E_fib σ) Unit)
    (mark : ∀ σ : K →+* ℂ, P.Φ s ≃ InfinitePlace (E_fib σ) × Unit)
    (hact : ∀ (σ : K →+* ℂ) (a : 𝓞 (P.E s)) v, letI := hModB σ
      (u σ).expMap ((Matrix.diagonal fun q ↦ σ (emb ((mark σ).symm q) (a : P.E s))).mulVec v) =
        a • (u σ).expMap v)
    -- Geometric special-fibre Raynaud separating rows at every maximal ideal `Q` of `𝓞 K`
    (h_spec_rows : ∀ (Q : Ideal (𝓞 K)), Q.IsMaximal →
      ∃ (pQ : ℕ) (_ : Fact pQ.Prime) (Ω : Type) (_ : Field Ω) (ρΩ : 𝓞 K →+* Ω)
        (ι' : Type) (_ : Fintype ι') (U : A_s.left.Opens) (z' : ι' → Γ(A_s.left, U))
        (M_Q : 𝓞 (P.E s) → Matrix ι' ι' (of Ω)),
        (pQ : 𝓞 K) ∈ Q ∧ RingHom.ker ρΩ = Q ∧
        (letI := hMod; New.IsLieChart A_s (Spec.map (ofHom ρΩ)) U z' M_Q) ∧
        ∀ wE ∈ finPlacesAbove (P.E s) pQ,
          ∃ (J : Type) (G : J → ι' → Ω) (μ : J → Ω) (a₀ : 𝓞 (P.E s)),
            Function.Injective μ ∧
            (∀ (j : J) (v : ι' → Ω), (∀ b ∈ wE.asIdeal, (M_Q b).mulVec v = 0) →
              G j ⬝ᵥ ((M_Q a₀).mulVec v) = μ j * (G j ⬝ᵥ v)) ∧
            ∀ v : ι' → Ω, (∀ b ∈ wE.asIdeal, (M_Q b).mulVec v = 0) →
              (∀ j, G j ⬝ᵥ v = 0) → v = 0) :
    ∃ (V : A_s.left.Opens) (z : P.Φ s → Γ(A_s.left, V))
      (_ : letI := hMod; New.IsLieChart A_s (genericBase K) V z
        (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ emb τ (a : P.E s)))
      (L : IntermediateField ℚ ℂ) (_ : NumberField L) (hKL : K ≤ L),
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (hLT : L ≤ T),
        letI := (IntermediateField.inclusion (hKL.trans hLT)).toAlgebra
        ∀ (A_T : Over (Spec (of (𝓞 T)))) [New.AddObj A_T] (hModT : New.ModuleObj (𝓞 (P.E s)) A_T)
          (p_bc : (Over.map (intBase K T)).obj A_T ⟶ A_s),
          (letI := hMod; letI := hModT; IsGroupBaseChange (intBase K T) p_bc) →
        ∃ (β : P.Φ s → T) (V' : A_T.left.Opens) (hV : V' ≤ p_bc.left ⁻¹ᵁ V)
          (u_sc : P.Φ s → Γ(A_T.left, V')),
          let z' : P.Φ s → Γ(A_T.left, V') := scaleChart hV u_sc (pullChart p_bc z)
          let t_base : (K →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embK τ ↦
            letI := hMod; letI := hModB embK.toRingHom
            (fderiv ℂ (fun v ↦ PointFn.ofSection (z τ) (of ℂ)
              ((fibrePointEquiv (hp embK.toRingHom) ((u embK.toRingHom).expMap v)).left))
              0 (Pi.single (mark embK.toRingHom τ) 1))⁻¹
          let t_prim : (T →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embT τ ↦
            embT (β τ) * t_base (embT.comp (IntermediateField.inclusion (hKL.trans hLT))) τ
          (∀ τ, β τ ≠ 0) ∧
          (∀ embT τ, t_prim embT τ ≠ 0) ∧
          (letI := hModT; New.IsLieChart A_T (genericBase T) V' z'
            (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦
              (IntermediateField.inclusion (hKL.trans hLT)) (emb τ (a : P.E s)))) ∧
          (∀ σ : T →+* ℂ,
            IsPeriodDatum A_T z' σ (Matrix.diagonal (t_prim (RingHom.equivRatAlgHom T ℂ σ))) 1) ∧
          (∀ (τ : P.Φ s) (c : T), c • (Pi.single τ 1 : P.Φ s → T) ∈ lieLattice A_T z' ↔
            IsIntegral ℤ c) ∧
          ∑ τ : P.Φ s, New.avgOverComplexEmbs T (fun embT ↦ Real.log (‖t_prim embT τ‖ ^ 2)) =
            2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
              stageDiscrCorrection P s := by
  obtain ⟨V₀, z₀, m₀, hm₀⟩ := by
    let := hMod
    exact New.exists_isLieChart (O := 𝓞 (P.E s)) hsm (genericBase K)
  have hz₀_fin : letI := hMod; New.IsLieChart A_s (genericBase K) V₀ z₀
      (fun a ↦ (m₀ a).map (𝟙 (of K))) := hm₀ (by simp)
  let eFin : (InfinitePlace (P.E s) × Unit) ≃ Fin (Fintype.card (P.Φ s)) :=
    (Equiv.prodUnique (InfinitePlace (P.E s)) Unit).trans (Fintype.equivFin (P.Φ s))
  have hz₀ : letI := hMod; New.IsLieChart A_s (genericBase K) V₀ (z₀ ∘ eFin)
      (fun a ↦ ((m₀ a).map (𝟙 (of K))).submatrix eFin eFin) := by
    let := hMod
    exact hz₀_fin.reindex eFin
  have hχ_sepK (i j : InfinitePlace (P.E s) × Unit) (hij : i ≠ j) :
      ∃ a : 𝓞 (P.E s), emb i.1 (a : P.E s) ≠ emb j.1 (a : P.E s) := by
    obtain ⟨a, ha⟩ := New.Arakelov.pairwise_distinct_cmEmb_ringOfIntegers (Equiv.refl (P.Φ s)) i j hij
    refine ⟨a, fun h_eq ↦ ha ?_⟩
    have h_val := congrArg (fun x : K ↦ (x : ℂ)) h_eq
    simpa only [Equiv.refl_apply, hemb] using h_val
  have hact_id' (a : 𝓞 (P.E s)) (v : InfinitePlace (P.E s) × Unit → ℂ) :
      letI := hModB₀
      u_id.expMap ((Matrix.diagonal fun i ↦ K.val.toRingHom (emb i.1 (a : P.E s))).mulVec v) =
        a • u_id.expMap v := by
    have hdiag : (fun i : InfinitePlace (P.E s) × Unit ↦ K.val.toRingHom (emb i.1 (a : P.E s))) =
        fun i ↦ Φ i.1 (a : P.E s) := funext fun i ↦ hemb i.1 (a : P.E s)
    rw [hdiag]
    exact hact_id a v
  obtain ⟨V, hV, w_lin, _, _, hz_eig_prod, -, -⟩ := by
    let := hMod; let := hModB₀
    exact New.Arakelov.exists_eigenChart_isPeriodDatum hz₀ hp₀ u_id hlat_id
      (fun a i ↦ emb i.1 (a : P.E s)) hact_id' hχ_sepK
  let eProd : P.Φ s ≃ InfinitePlace (P.E s) × Unit :=
    (Equiv.prodUnique (InfinitePlace (P.E s)) Unit).symm
  let z_eig : P.Φ s → Γ(A_s.left, V) := linearChart hV w_lin (z₀ ∘ eFin) ∘ eProd
  have hz_eig : letI := hMod; New.IsLieChart A_s (genericBase K) V z_eig
      (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ emb τ (a : P.E s)) := by
    have hre : letI := hMod; New.IsLieChart A_s (genericBase K) V z_eig
        (fun a : 𝓞 (P.E s) ↦
          (Matrix.diagonal fun i : InfinitePlace (P.E s) × Unit ↦ emb i.1 (a : P.E s)).submatrix
            eProd eProd) := by
      let := hMod
      exact hz_eig_prod.reindex eProd
    have hmeq : (fun a : 𝓞 (P.E s) ↦
        (Matrix.diagonal fun i : InfinitePlace (P.E s) × Unit ↦ emb i.1 (a : P.E s)).submatrix
          eProd eProd) =
        (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ emb τ (a : P.E s)) := by
      funext a; ext τ₁ τ₂
      simp only [Matrix.submatrix_apply]
      by_cases h : τ₁ = τ₂
      · subst h; simp [eProd]
      · simp [h, eProd.injective.ne h]
    rw [hmeq] at hre
    exact hre
  obtain ⟨L, hNFL, hKL, hT⟩ :=
    exists_primitive_detHeight_of_conjugateFock_hostVariety_and_rows P s M hN hN_par u₀
      hu₀_smul hu₀_L e_F emb hemb e_cm hsm hMod hz_eig (fun _ ↦ rfl) E_fib B hModB p hp u
      hlat mark hact h_spec_rows
  exact ⟨V, z_eig, hz_eig, L, hNFL, hKL, hT⟩

/-- **Ultimate Record-92 non-vacuous, chart-free, primitivity-free, product-iso-free, `h_idx`-free
`hμ_avg` bridge on `erh-14`'s ONE geometric Faltings height `M.height P.vacuumBottomCMType`:**
combines `exists_eigenChart_and_primitive_detHeight_of_conjugateFock_and_rows` with
`hAvg : ERH.YuanZhangAveraged P M.height` and `hμ_const` to deliver exact
`avgOverComplexEmbs T (log ‖t_prim · τ‖²) = -Real.log (P.bigOmega s)` for every `τ : P.Φ s`. -/
theorem exists_eigenChart_and_primitive_avg_of_conjugateFock_and_rows
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M.height)
    {A_F : Over (Spec (of ℂ))} [New.IsAbelianScheme A_F] [New.ModuleObj (𝓞 P.F) A_F]
    {κ : Type} [Finite κ] {N : New.LineBundle A_F.left κ}
    (hN : N.IsProjEmbedding A_F.hom) (hN_par : N.picClass.ParallelogramLaw)
    (u₀ : New.Uniformisation A_F (P.vacuumBottomCMType.1 → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 P.F) (z : P.vacuumBottomCMType.1 → ℂ),
      u₀.expMap (fun σ ↦ σ.val (d : P.F) * z σ) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔
      ∃ γ : 𝓞 P.F, (fun σ : P.vacuumBottomCMType.1 ↦ σ.val (γ : P.F)) = z)
    (e_F : A_F ≅ (Over.pullback (complexBase (M.embK P.vacuumBottomCMType))).obj
      (M.A P.vacuumBottomCMType))
    [New.IsAdditive e_F.hom]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (emb : P.Φ s → (P.E s →+* K)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {A_s : Over (Spec (of (𝓞 K)))} [New.IsAbelianScheme A_s]
    (e_cm : P.cmVariety s ≅ (Over.pullback (complexBase K.val.toRingHom)).obj A_s)
    [New.IsAdditive e_cm.hom]
    (hsm : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A_s.hom)
    (hMod : New.ModuleObj (𝓞 (P.E s)) A_s)
    {B₀ : Over (Spec (of ℂ))} [New.AddObj B₀] (hModB₀ : New.ModuleObj (𝓞 (P.E s)) B₀)
    {p₀ : (Over.map (complexBase K.val.toRingHom)).obj B₀ ⟶ A_s}
    (hp₀ : letI := hMod; letI := hModB₀
      New.IsGroupBaseChange (complexBase K.val.toRingHom) (R := 𝓞 (P.E s)) p₀)
    (u_id : New.Uniformisation B₀ (InfinitePlace (P.E s) × Unit → ℂ))
    (hlat_id : u_id.lattice = New.realLattice (P.E s) Unit)
    (hact_id : ∀ (a : 𝓞 (P.E s)) v, letI := hModB₀
      u_id.expMap ((Matrix.diagonal fun i ↦ Φ i.1 (a : P.E s)).mulVec v) = a • u_id.expMap v)
    (E_fib : (K →+* ℂ) → Type) [∀ σ, Field (E_fib σ)] [∀ σ, CMType (E_fib σ)]
    [∀ σ, WeilData (E_fib σ)]
    (B : (K →+* ℂ) → Over (Spec (of ℂ))) [∀ σ, New.AddObj (B σ)]
    (hModB : ∀ σ, New.ModuleObj (𝓞 (P.E s)) (B σ))
    (p : ∀ σ : K →+* ℂ, (Over.map (complexBase σ)).obj (B σ) ⟶ A_s)
    (hp : ∀ σ : K →+* ℂ, letI := hMod; letI := hModB σ
      New.IsGroupBaseChange (complexBase σ) (R := 𝓞 (P.E s)) (p σ))
    (u : ∀ σ : K →+* ℂ, New.Uniformisation (B σ) (InfinitePlace (E_fib σ) × Unit → ℂ))
    (hlat : ∀ σ : K →+* ℂ, (u σ).lattice = New.realLattice (E_fib σ) Unit)
    (mark : ∀ σ : K →+* ℂ, P.Φ s ≃ InfinitePlace (E_fib σ) × Unit)
    (hact : ∀ (σ : K →+* ℂ) (a : 𝓞 (P.E s)) v, letI := hModB σ
      (u σ).expMap ((Matrix.diagonal fun q ↦ σ (emb ((mark σ).symm q) (a : P.E s))).mulVec v) =
        a • (u σ).expMap v)
    (h_spec_rows : ∀ (Q : Ideal (𝓞 K)), Q.IsMaximal →
      ∃ (pQ : ℕ) (_ : Fact pQ.Prime) (Ω : Type) (_ : Field Ω) (ρΩ : 𝓞 K →+* Ω)
        (ι' : Type) (_ : Fintype ι') (U : A_s.left.Opens) (z' : ι' → Γ(A_s.left, U))
        (M_Q : 𝓞 (P.E s) → Matrix ι' ι' (of Ω)),
        (pQ : 𝓞 K) ∈ Q ∧ RingHom.ker ρΩ = Q ∧
        (letI := hMod; New.IsLieChart A_s (Spec.map (ofHom ρΩ)) U z' M_Q) ∧
        ∀ wE ∈ finPlacesAbove (P.E s) pQ,
          ∃ (J : Type) (G : J → ι' → Ω) (μ : J → Ω) (a₀ : 𝓞 (P.E s)),
            Function.Injective μ ∧
            (∀ (j : J) (v : ι' → Ω), (∀ b ∈ wE.asIdeal, (M_Q b).mulVec v = 0) →
              G j ⬝ᵥ ((M_Q a₀).mulVec v) = μ j * (G j ⬝ᵥ v)) ∧
            ∀ v : ι' → Ω, (∀ b ∈ wE.asIdeal, (M_Q b).mulVec v = 0) →
              (∀ j, G j ⬝ᵥ v = 0) → v = 0) :
    ∃ (V : A_s.left.Opens) (z : P.Φ s → Γ(A_s.left, V))
      (_ : letI := hMod; New.IsLieChart A_s (genericBase K) V z
        (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ emb τ (a : P.E s)))
      (L : IntermediateField ℚ ℂ) (_ : NumberField L) (hKL : K ≤ L),
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (hLT : L ≤ T),
        letI := (IntermediateField.inclusion (hKL.trans hLT)).toAlgebra
        ∀ (A_T : Over (Spec (of (𝓞 T)))) [New.AddObj A_T] (hModT : New.ModuleObj (𝓞 (P.E s)) A_T)
          (p_bc : (Over.map (intBase K T)).obj A_T ⟶ A_s),
          (letI := hMod; letI := hModT; IsGroupBaseChange (intBase K T) p_bc) →
        ∃ (β : P.Φ s → T) (V' : A_T.left.Opens) (hV : V' ≤ p_bc.left ⁻¹ᵁ V)
          (u_sc : P.Φ s → Γ(A_T.left, V')),
          let z' : P.Φ s → Γ(A_T.left, V') := scaleChart hV u_sc (pullChart p_bc z)
          let t_base : (K →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embK τ ↦
            letI := hMod; letI := hModB embK.toRingHom
            (fderiv ℂ (fun v ↦ PointFn.ofSection (z τ) (of ℂ)
              ((fibrePointEquiv (hp embK.toRingHom) ((u embK.toRingHom).expMap v)).left))
              0 (Pi.single (mark embK.toRingHom τ) 1))⁻¹
          let t_prim : (T →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embT τ ↦
            embT (β τ) * t_base (embT.comp (IntermediateField.inclusion (hKL.trans hLT))) τ
          (∀ τ, β τ ≠ 0) ∧
          (∀ embT τ, t_prim embT τ ≠ 0) ∧
          (letI := hModT; New.IsLieChart A_T (genericBase T) V' z'
            (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦
              (IntermediateField.inclusion (hKL.trans hLT)) (emb τ (a : P.E s)))) ∧
          (∀ σ : T →+* ℂ,
            IsPeriodDatum A_T z' σ (Matrix.diagonal (t_prim (RingHom.equivRatAlgHom T ℂ σ))) 1) ∧
          (∀ (τ : P.Φ s) (c : T), c • (Pi.single τ 1 : P.Φ s → T) ∈ lieLattice A_T z' ↔
            IsIntegral ℤ c) ∧
          (∑ τ : P.Φ s, New.avgOverComplexEmbs T (fun embT ↦ Real.log (‖t_prim embT τ‖ ^ 2)) =
            2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
              stageDiscrCorrection P s) ∧
          ((∀ τ₁ τ₂ : P.Φ s,
              New.avgOverComplexEmbs T (fun embT ↦ Real.log (‖t_prim embT τ₁‖ ^ 2)) =
                New.avgOverComplexEmbs T (fun embT ↦ Real.log (‖t_prim embT τ₂‖ ^ 2))) →
            ∀ τ : P.Φ s,
              New.avgOverComplexEmbs T (fun embT ↦ Real.log (‖t_prim embT τ‖ ^ 2)) =
                -Real.log (P.bigOmega s)) := by
  obtain ⟨V, z, hz, L, hNFL, hKL, hT⟩ :=
    exists_eigenChart_and_primitive_detHeight_of_conjugateFock_and_rows P s M hN hN_par u₀
      hu₀_smul hu₀_L e_F emb hemb e_cm hsm hMod hModB₀ hp₀ u_id hlat_id hact_id E_fib B hModB
      p hp u hlat mark hact h_spec_rows
  refine ⟨V, z, hz, L, hNFL, hKL, fun T hNFT hLT ↦ ?_⟩
  let := (IntermediateField.inclusion (hKL.trans hLT)).toAlgebra
  intro A_T hAddT hModT p_bc h_bc
  obtain ⟨β, V', hV', u_sc, hβ0, ht_prim, hz', h_per_T, hprim_sc, hμ_det⟩ :=
    hT T hLT A_T hModT p_bc h_bc
  refine ⟨β, V', hV', u_sc, hβ0, ht_prim, hz', h_per_T, hprim_sc, hμ_det, fun hμ_const τ ↦ ?_⟩
  exact avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight P s M hAvg
    _ hμ_const hμ_det τ

/-- **Unified Lane Heights `hμ_avg` theorem (`carbon-4` + `carbon-21` + `erh-1` + `erh-12` +
`erh-14` + `erh-15` + `erh-32`):**
combines our Record-92 non-vacuous `exists_eigenChart_and_primitive_detHeight_of_conjugateFock_and_rows`
with `carbon-21`'s general-`k` geometric `hμ_const` theorem
(`ERH.MarkedCMScaleConstancy.avgOverComplexEmbs_const_of_polarized_isogeny_cocycle`) and
`hAvg : ERH.YuanZhangAveraged P M.height` to discharge BOTH `hμ_const` and `hμ_det` and prove
`avgOverComplexEmbs T (log ‖t_prim · τ‖²) = -Real.log (P.bigOmega s)` for every `τ : P.Φ s` over
every normal finite extension `T ≥ L` — with ZERO `V/z/m/hz`, ZERO `hprim`/`h_eig`, ZERO `m_pow/ε`,
ZERO `h_cyc`, ZERO `h_idx`, ZERO `h_stable`, ZERO `HasProjEmbedding`, and ZERO Record-92
fixed-lattice vacuity! -/
theorem exists_eigenChart_and_primitive_avg_of_conjugateFock_rows_and_cocycle
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M.height)
    {A_F : Over (Spec (of ℂ))} [New.IsAbelianScheme A_F] [New.ModuleObj (𝓞 P.F) A_F]
    {κ : Type} [Finite κ] {N : New.LineBundle A_F.left κ}
    (hN : N.IsProjEmbedding A_F.hom) (hN_par : N.picClass.ParallelogramLaw)
    (u₀ : New.Uniformisation A_F (P.vacuumBottomCMType.1 → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 P.F) (z : P.vacuumBottomCMType.1 → ℂ),
      u₀.expMap (fun σ ↦ σ.val (d : P.F) * z σ) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔
      ∃ γ : 𝓞 P.F, (fun σ : P.vacuumBottomCMType.1 ↦ σ.val (γ : P.F)) = z)
    (e_F : A_F ≅ (Over.pullback (complexBase (M.embK P.vacuumBottomCMType))).obj
      (M.A P.vacuumBottomCMType))
    [New.IsAdditive e_F.hom]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (emb : P.Φ s → (P.E s →+* K)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {A_s : Over (Spec (of (𝓞 K)))} [New.IsAbelianScheme A_s]
    (e_cm : P.cmVariety s ≅ (Over.pullback (complexBase K.val.toRingHom)).obj A_s)
    [New.IsAdditive e_cm.hom]
    (hsm : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A_s.hom)
    (hMod : New.ModuleObj (𝓞 (P.E s)) A_s)
    {B₀ : Over (Spec (of ℂ))} [New.AddObj B₀] (hModB₀ : New.ModuleObj (𝓞 (P.E s)) B₀)
    {p₀ : (Over.map (complexBase K.val.toRingHom)).obj B₀ ⟶ A_s}
    (hp₀ : letI := hMod; letI := hModB₀
      New.IsGroupBaseChange (complexBase K.val.toRingHom) (R := 𝓞 (P.E s)) p₀)
    (u_id : New.Uniformisation B₀ (InfinitePlace (P.E s) × Unit → ℂ))
    (hlat_id : u_id.lattice = New.realLattice (P.E s) Unit)
    (hact_id : ∀ (a : 𝓞 (P.E s)) v, letI := hModB₀
      u_id.expMap ((Matrix.diagonal fun i ↦ Φ i.1 (a : P.E s)).mulVec v) = a • u_id.expMap v)
    (E_fib : (K →+* ℂ) → Type) [∀ σ, Field (E_fib σ)] [∀ σ, CMType (E_fib σ)]
    [∀ σ, WeilData (E_fib σ)]
    (B : (K →+* ℂ) → Over (Spec (of ℂ))) [∀ σ, New.AddObj (B σ)]
    (hModB : ∀ σ, New.ModuleObj (𝓞 (P.E s)) (B σ))
    (p : ∀ σ : K →+* ℂ, (Over.map (complexBase σ)).obj (B σ) ⟶ A_s)
    (hp : ∀ σ : K →+* ℂ, letI := hMod; letI := hModB σ
      New.IsGroupBaseChange (complexBase σ) (R := 𝓞 (P.E s)) (p σ))
    (u : ∀ σ : K →+* ℂ, New.Uniformisation (B σ) (InfinitePlace (E_fib σ) × Unit → ℂ))
    (hlat : ∀ σ : K →+* ℂ, (u σ).lattice = New.realLattice (E_fib σ) Unit)
    (mark : ∀ σ : K →+* ℂ, P.Φ s ≃ InfinitePlace (E_fib σ) × Unit)
    (hact : ∀ (σ : K →+* ℂ) (a : 𝓞 (P.E s)) v, letI := hModB σ
      (u σ).expMap ((Matrix.diagonal fun q ↦ σ (emb ((mark σ).symm q) (a : P.E s))).mulVec v) =
        a • (u σ).expMap v)
    (h_spec_rows : ∀ (Q : Ideal (𝓞 K)), Q.IsMaximal →
      ∃ (pQ : ℕ) (_ : Fact pQ.Prime) (Ω : Type) (_ : Field Ω) (ρΩ : 𝓞 K →+* Ω)
        (ι' : Type) (_ : Fintype ι') (U : A_s.left.Opens) (z' : ι' → Γ(A_s.left, U))
        (M_Q : 𝓞 (P.E s) → Matrix ι' ι' (of Ω)),
        (pQ : 𝓞 K) ∈ Q ∧ RingHom.ker ρΩ = Q ∧
        (letI := hMod; New.IsLieChart A_s (Spec.map (ofHom ρΩ)) U z' M_Q) ∧
        ∀ wE ∈ finPlacesAbove (P.E s) pQ,
          ∃ (J : Type) (G : J → ι' → Ω) (μ : J → Ω) (a₀ : 𝓞 (P.E s)),
            Function.Injective μ ∧
            (∀ (j : J) (v : ι' → Ω), (∀ b ∈ wE.asIdeal, (M_Q b).mulVec v = 0) →
              G j ⬝ᵥ ((M_Q a₀).mulVec v) = μ j * (G j ⬝ᵥ v)) ∧
            ∀ v : ι' → Ω, (∀ b ∈ wE.asIdeal, (M_Q b).mulVec v = 0) →
              (∀ j, G j ⬝ᵥ v = 0) → v = 0) :
    ∃ (V : A_s.left.Opens) (z : P.Φ s → Γ(A_s.left, V))
      (_ : letI := hMod; New.IsLieChart A_s (genericBase K) V z
        (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ emb τ (a : P.E s)))
      (L : IntermediateField ℚ ℂ) (_ : NumberField L) (hKL : K ≤ L),
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] [Normal ℚ T] (hLT : L ≤ T),
        letI := (IntermediateField.inclusion (hKL.trans hLT)).toAlgebra
        ∀ (A_T : Over (Spec (of (𝓞 T)))) [New.AddObj A_T] (hModT : New.ModuleObj (𝓞 (P.E s)) A_T)
          (p_bc : (Over.map (intBase K T)).obj A_T ⟶ A_s),
          (letI := hMod; letI := hModT; IsGroupBaseChange (intBase K T) p_bc) →
        ∃ (β : P.Φ s → T) (V' : A_T.left.Opens) (hV : V' ≤ p_bc.left ⁻¹ᵁ V)
          (u_sc : P.Φ s → Γ(A_T.left, V')),
          let z' : P.Φ s → Γ(A_T.left, V') := scaleChart hV u_sc (pullChart p_bc z)
          let embT : P.Φ s → (P.E s →+* T) :=
            fun τ ↦ (IntermediateField.inclusion (hKL.trans hLT)).toRingHom.comp (emb τ)
          let t_base : (K →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embK τ ↦
            letI := hMod; letI := hModB embK.toRingHom
            (fderiv ℂ (fun v ↦ PointFn.ofSection (z τ) (of ℂ)
              ((fibrePointEquiv (hp embK.toRingHom) ((u embK.toRingHom).expMap v)).left))
              0 (Pi.single (mark embK.toRingHom τ) 1))⁻¹
          let t_prim : (T →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embT' τ ↦
            embT' (β τ) * t_base (embT'.comp (IntermediateField.inclusion (hKL.trans hLT))) τ
          (∀ τ, β τ ≠ 0) ∧
          (∀ embT' τ, t_prim embT' τ ≠ 0) ∧
          (letI := hModT; New.IsLieChart A_T (genericBase T) V' z'
            (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ embT τ (a : P.E s))) ∧
          (∀ σ : T →+* ℂ,
            IsPeriodDatum A_T z' σ (Matrix.diagonal (t_prim (RingHom.equivRatAlgHom T ℂ σ))) 1) ∧
          (∀ (τ : P.Φ s) (c : T), c • (Pi.single τ 1 : P.Φ s → T) ∈ lieLattice A_T z' ↔
            IsIntegral ℤ c) ∧
          ((∀ (τ₁ τ₂ : P.Φ s) (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ),
              P.placePerm s σ hσ τ₁ = τ₂ →
              ∃ (𝔨 : Ideal (𝓞 (P.E s))) (r : P.E s) (c : 𝓞 T),
                𝔨 ≠ ⊥ ∧ r ≠ 0 ∧ |(Algebra.norm ℚ r : ℝ)| = (𝔨.absNorm : ℝ) ^ 2 ∧
                Ideal.span {c} = Ideal.map (New.Arakelov.ringOfIntegersMap (embT τ₂)) 𝔨 ∧
                ∀ η : T →ₐ[ℚ] ℂ,
                  ‖t_prim (η.comp
                    (ERH.MarkedCMScaleConstancy.restrictRingEquivToNormal T σ).toAlgHom) τ₁‖ ^ 2 =
                    (‖η (embT τ₂ r)‖ / ‖η (c : T)‖ ^ 2) * ‖t_prim η τ₂‖ ^ 2) →
            ∀ τ : P.Φ s,
              New.avgOverComplexEmbs T (fun embT' ↦ Real.log (‖t_prim embT' τ‖ ^ 2)) =
                -Real.log (P.bigOmega s)) := by
  obtain ⟨V, z, hz, L, hNFL, hKL, hT⟩ :=
    exists_eigenChart_and_primitive_detHeight_of_conjugateFock_and_rows P s M hN hN_par u₀
      hu₀_smul hu₀_L e_F emb hemb e_cm hsm hMod hModB₀ hp₀ u_id hlat_id hact_id E_fib B hModB
      p hp u hlat mark hact h_spec_rows
  refine ⟨V, z, hz, L, hNFL, hKL, fun T hNFT hNormT hLT ↦ ?_⟩
  let := (IntermediateField.inclusion (hKL.trans hLT)).toAlgebra
  intro A_T hAddT hModT p_bc h_bc
  obtain ⟨β, V', hV', u_sc, hβ0, ht_prim, hz', h_per_T, hprim_sc, hμ_det⟩ :=
    hT T hLT A_T hModT p_bc h_bc
  refine ⟨β, V', hV', u_sc, hβ0, ht_prim, hz', h_per_T, hprim_sc, fun h_cocycle τ ↦ ?_⟩
  have hμ_const := ERH.MarkedCMScaleConstancy.avgOverComplexEmbs_const_of_polarized_isogeny_cocycle
    P s (fun τ' ↦ (IntermediateField.inclusion (hKL.trans hLT)).toRingHom.comp (emb τ'))
    _ ht_prim h_cocycle
  exact avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight P s M hAvg
    _ hμ_const hμ_det τ

/-- **Ultimate `IntegralCMStage` Lane Heights `hμ_det` + `hμ_avg` Assembly (ZERO Raynaud `h_spec_rows`,
ZERO `h_cyc`, ZERO `h_idx`, ZERO `hprim`, ZERO `V/z/m/hz`, ZERO `B₀/u_id/hlat_id`, ZERO `m_pow/ε`,
ZERO `HasProjEmbedding`, ZERO Record-92 fixed-lattice vacuity!):**
on an actual `M_stage : ERH.VacuumDescent.CubicalFibreModel.IntegralCMStage P s K`, discharges:
* `h_cyc` unconditionally via `erh-15` + `erh-17`'s `M_stage.exists_generator_lieLattice`;
* the `𝓞 (P.E s)`-eigen-chart `z_eig` automatically via `erh-32`'s `exists_eigenChart_isPeriodDatum`
  using `M_stage.uniformisation`, `M_stage.lattice`, and `M_stage.cm_marked`;
* Node (S) automatically via `erh-12`'s `exists_complex_powObj_stableProductIso` from the host variety `A_F`;
* per-embedding diagonal period data via `erh-1`'s `periodDatum_of_conjugate_fock`;
* the finite principalising extension `L ≥ K`, primitive eigen-chart `z'`, and `t_prim` over every
  normal `T ≥ L` via `erh-14`'s `ERH.exists_primitive_chart` + `scaleChart_inv` + our `(L2)` &
  `h_cyc_baseChange`/`h_cyc_scale`; and
* `hμ_const` → `hμ_avg = -Real.log (P.bigOmega s)` via `carbon-21`'s
  `MarkedCMScaleConstancy.avgOverComplexEmbs_const_of_polarized_isogeny_cocycle`! -/
theorem exists_eigenChart_and_primitive_avg_of_integralCMStage
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M.height)
    {A_F : Over (Spec (of ℂ))} [New.IsAbelianScheme A_F] [New.ModuleObj (𝓞 P.F) A_F]
    {κ : Type} [Finite κ] {N : New.LineBundle A_F.left κ}
    (hN : N.IsProjEmbedding A_F.hom) (hN_par : N.picClass.ParallelogramLaw)
    (u₀ : New.Uniformisation A_F (P.vacuumBottomCMType.1 → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 P.F) (z : P.vacuumBottomCMType.1 → ℂ),
      u₀.expMap (fun σ ↦ σ.val (d : P.F) * z σ) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔
      ∃ γ : 𝓞 P.F, (fun σ : P.vacuumBottomCMType.1 ↦ σ.val (γ : P.F)) = z)
    (e_F : A_F ≅ (Over.pullback (complexBase (M.embK P.vacuumBottomCMType))).obj
      (M.A P.vacuumBottomCMType))
    [New.IsAdditive e_F.hom]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (M_stage : ERH.VacuumDescent.CubicalFibreModel.IntegralCMStage P s K)
    (emb : P.Φ s → (P.E s →+* K)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    (e_cm : P.cmVariety s ≅
      (Over.pullback (complexBase K.val.toRingHom)).obj M_stage.principal.group)
    [New.IsAdditive e_cm.hom]
    (E_fib : (K →+* ℂ) → Type) [∀ σ, Field (E_fib σ)] [∀ σ, CMType (E_fib σ)]
    [∀ σ, WeilData (E_fib σ)]
    (B : (K →+* ℂ) → Over (Spec (of ℂ))) [∀ σ, New.AddObj (B σ)]
    (hModB : ∀ σ, New.ModuleObj (𝓞 (P.E s)) (B σ))
    (p : ∀ σ : K →+* ℂ, (Over.map (complexBase σ)).obj (B σ) ⟶ M_stage.principal.group)
    (hp : ∀ σ : K →+* ℂ, letI := M_stage.action; letI := hModB σ
      New.IsGroupBaseChange (complexBase σ) (R := 𝓞 (P.E s)) (p σ))
    (u : ∀ σ : K →+* ℂ, New.Uniformisation (B σ) (InfinitePlace (E_fib σ) × Unit → ℂ))
    (hlat : ∀ σ : K →+* ℂ, (u σ).lattice = New.realLattice (E_fib σ) Unit)
    (mark : ∀ σ : K →+* ℂ, P.Φ s ≃ InfinitePlace (E_fib σ) × Unit)
    (hact : ∀ (σ : K →+* ℂ) (a : 𝓞 (P.E s)) v, letI := hModB σ
      (u σ).expMap ((Matrix.diagonal fun q ↦ σ (emb ((mark σ).symm q) (a : P.E s))).mulVec v) =
        a • (u σ).expMap v) :
    ∃ (V : M_stage.principal.group.left.Opens) (z : P.Φ s → Γ(M_stage.principal.group.left, V))
      (_ : letI := M_stage.action; New.IsLieChart M_stage.principal.group (genericBase K) V z
        (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ emb τ (a : P.E s)))
      (L : IntermediateField ℚ ℂ) (_ : NumberField L) (hKL : K ≤ L),
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] [Normal ℚ T] (hLT : L ≤ T),
        letI := (IntermediateField.inclusion (hKL.trans hLT)).toAlgebra
        ∀ (A_T : Over (Spec (of (𝓞 T)))) [New.AddObj A_T] (hModT : New.ModuleObj (𝓞 (P.E s)) A_T)
          (p_bc : (Over.map (intBase K T)).obj A_T ⟶ M_stage.principal.group),
          (letI := M_stage.action; letI := hModT; IsGroupBaseChange (intBase K T) p_bc) →
        ∃ (β : P.Φ s → T) (V' : A_T.left.Opens) (hV : V' ≤ p_bc.left ⁻¹ᵁ V)
          (u_sc : P.Φ s → Γ(A_T.left, V')),
          let z' : P.Φ s → Γ(A_T.left, V') := scaleChart hV u_sc (pullChart p_bc z)
          let embT : P.Φ s → (P.E s →+* T) :=
            fun τ ↦ (IntermediateField.inclusion (hKL.trans hLT)).toRingHom.comp (emb τ)
          let t_base : (K →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embK τ ↦
            letI := M_stage.action; letI := hModB embK.toRingHom
            (fderiv ℂ (fun v ↦ PointFn.ofSection (z τ) (of ℂ)
              ((fibrePointEquiv (hp embK.toRingHom) ((u embK.toRingHom).expMap v)).left))
              0 (Pi.single (mark embK.toRingHom τ) 1))⁻¹
          let t_prim : (T →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embT' τ ↦
            embT' (β τ) * t_base (embT'.comp (IntermediateField.inclusion (hKL.trans hLT))) τ
          (∀ τ, β τ ≠ 0) ∧
          (∀ embT' τ, t_prim embT' τ ≠ 0) ∧
          (letI := hModT; New.IsLieChart A_T (genericBase T) V' z'
            (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ embT τ (a : P.E s))) ∧
          (∀ σ : T →+* ℂ,
            IsPeriodDatum A_T z' σ (Matrix.diagonal (t_prim (RingHom.equivRatAlgHom T ℂ σ))) 1) ∧
          (∀ (τ : P.Φ s) (c : T), c • (Pi.single τ 1 : P.Φ s → T) ∈ lieLattice A_T z' ↔
            IsIntegral ℤ c) ∧
          (∑ τ : P.Φ s, New.avgOverComplexEmbs T (fun embT' ↦ Real.log (‖t_prim embT' τ‖ ^ 2)) =
            2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
              stageDiscrCorrection P s) ∧
          ((∀ (τ₁ τ₂ : P.Φ s) (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ),
              P.placePerm s σ hσ τ₁ = τ₂ →
              ∃ (𝔨 : Ideal (𝓞 (P.E s))) (r : P.E s) (c : 𝓞 T),
                𝔨 ≠ ⊥ ∧ r ≠ 0 ∧ |(Algebra.norm ℚ r : ℝ)| = (𝔨.absNorm : ℝ) ^ 2 ∧
                Ideal.span {c} = Ideal.map (New.Arakelov.ringOfIntegersMap (embT τ₂)) 𝔨 ∧
                ∀ η : T →ₐ[ℚ] ℂ,
                  ‖t_prim (η.comp
                    (ERH.MarkedCMScaleConstancy.restrictRingEquivToNormal T σ).toAlgHom) τ₁‖ ^ 2 =
                    (‖η (embT τ₂ r)‖ / ‖η (c : T)‖ ^ 2) * ‖t_prim η τ₂‖ ^ 2) →
            ∀ τ : P.Φ s,
              New.avgOverComplexEmbs T (fun embT' ↦ Real.log (‖t_prim embT' τ‖ ^ 2)) =
                -Real.log (P.bigOmega s)) := by
  let := M_stage.action
  have hsm : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) M_stage.principal.group.hom :=
    M_stage.relativeDimension
  obtain ⟨V₀, z₀, m₀, hm₀⟩ := New.exists_isLieChart (O := 𝓞 (P.E s)) hsm (genericBase K)
  have hz₀_fin : New.IsLieChart M_stage.principal.group (genericBase K) V₀ z₀
      (fun a ↦ (m₀ a).map (𝟙 (of K))) := hm₀ (by simp)
  let eFin : (InfinitePlace (P.E s) × Unit) ≃ Fin (Fintype.card (P.Φ s)) :=
    (Equiv.prodUnique (InfinitePlace (P.E s)) Unit).trans (Fintype.equivFin (P.Φ s))
  have hz₀ : New.IsLieChart M_stage.principal.group (genericBase K) V₀ (z₀ ∘ eFin)
      (fun a ↦ ((m₀ a).map (𝟙 (of K))).submatrix eFin eFin) := hz₀_fin.reindex eFin
  have hχ_sepK (i j : InfinitePlace (P.E s) × Unit) (hij : i ≠ j) :
      ∃ a : 𝓞 (P.E s), emb i.1 (a : P.E s) ≠ emb j.1 (a : P.E s) := by
    obtain ⟨a, ha⟩ := New.Arakelov.pairwise_distinct_cmEmb_ringOfIntegers (Equiv.refl (P.Φ s)) i j hij
    refine ⟨a, fun h_eq ↦ ha ?_⟩
    have h_val := congrArg (fun x : K ↦ (x : ℂ)) h_eq
    simpa only [Equiv.refl_apply, hemb] using h_val
  have hp₀ := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
    (A := M_stage.principal.group) (complexBase K.val.toRingHom)
  have hact_id (a : 𝓞 (P.E s)) (v : InfinitePlace (P.E s) × Unit → ℂ) :
      M_stage.uniformisation.expMap
        ((Matrix.diagonal fun i ↦ K.val.toRingHom (emb i.1 (a : P.E s))).mulVec v) =
        a • M_stage.uniformisation.expMap v := by
    have hdiag : (Matrix.diagonal fun i : InfinitePlace (P.E s) × Unit ↦
        K.val.toRingHom (emb i.1 (a : P.E s))).mulVec v = New.Space.cmActionFock (P.E s) Unit a v := by
      funext i
      rw [Matrix.mulVec_diagonal]
      change (emb i.1 (a : P.E s) : ℂ) * v i = Φ i.1 (a : P.E s) * v i
      rw [hemb i.1 (a : P.E s)]
    rw [hdiag]
    apply (fibrePointEquiv hp₀).injective
    rw [fibrePointEquiv_smul]
    exact M_stage.cm_marked a v
  obtain ⟨V, hV, w_lin, _, _, hz_eig_prod, -, -⟩ :=
    New.Arakelov.exists_eigenChart_isPeriodDatum hz₀ hp₀ M_stage.uniformisation M_stage.lattice
      (fun a i ↦ emb i.1 (a : P.E s)) hact_id hχ_sepK
  let eProd : P.Φ s ≃ InfinitePlace (P.E s) × Unit :=
    (Equiv.prodUnique (InfinitePlace (P.E s)) Unit).symm
  let z_eig : P.Φ s → Γ(M_stage.principal.group.left, V) :=
    linearChart hV w_lin (z₀ ∘ eFin) ∘ eProd
  have hz_eig : New.IsLieChart M_stage.principal.group (genericBase K) V z_eig
      (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ emb τ (a : P.E s)) := by
    have hre : New.IsLieChart M_stage.principal.group (genericBase K) V z_eig
        (fun a : 𝓞 (P.E s) ↦
          (Matrix.diagonal fun i : InfinitePlace (P.E s) × Unit ↦ emb i.1 (a : P.E s)).submatrix
            eProd eProd) := hz_eig_prod.reindex eProd
    have hmeq : (fun a : 𝓞 (P.E s) ↦
        (Matrix.diagonal fun i : InfinitePlace (P.E s) × Unit ↦ emb i.1 (a : P.E s)).submatrix
          eProd eProd) =
        (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ emb τ (a : P.E s)) := by
      funext a; ext τ₁ τ₂
      simp only [Matrix.submatrix_apply]
      by_cases h : τ₁ = τ₂
      · subst h; simp [eProd]
      · simp [h, eProd.injective.ne h]
    rw [hmeq] at hre
    exact hre
  -- Per-embedding diagonal period data via `erh-1` `periodDatum_of_conjugate_fock`
  have hm_sub (σ : K →+* ℂ) (a : 𝓞 (P.E s)) :
      ((Matrix.diagonal fun τ : P.Φ s ↦ emb τ (a : P.E s)).submatrix
        (mark σ).symm (mark σ).symm).map σ =
        Matrix.diagonal fun q ↦ σ (emb ((mark σ).symm q) (a : P.E s)) := by
    ext q₁ q₂
    simp only [Matrix.map_apply, Matrix.submatrix_apply]
    by_cases h : q₁ = q₂
    · subst h; simp
    · simp [h, (mark σ).symm.injective.ne h]
  have hsep (σ : K →+* ℂ) (q₁ q₂ : InfinitePlace (E_fib σ) × Unit) (hq : q₁ ≠ q₂) :
      ∃ a : 𝓞 (P.E s), σ (emb ((mark σ).symm q₁) (a : P.E s)) ≠
        σ (emb ((mark σ).symm q₂) (a : P.E s)) := by
    have hτ : (mark σ).symm q₁ ≠ (mark σ).symm q₂ := (mark σ).symm.injective.ne hq
    obtain ⟨a, ha⟩ := New.Arakelov.pairwise_distinct_cmEmb_ringOfIntegers (Equiv.refl (P.Φ s))
      ((mark σ).symm q₁, ()) ((mark σ).symm q₂, ()) (fun h ↦ hτ (congrArg Prod.fst h))
    refine ⟨a, fun h_eq ↦ ha ?_⟩
    have h_val := congrArg (fun x : K ↦ (x : ℂ)) (σ.injective h_eq)
    simpa only [Equiv.refl_apply, hemb] using h_val
  have hcf (σ : K →+* ℂ) := by
    let := hModB σ
    exact ERH.Colmez.periodDatum_of_conjugate_fock hz_eig (hp σ) (u σ) (hlat σ) (mark σ)
      (fun a q ↦ σ (emb ((mark σ).symm q) (a : P.E s))) (hm_sub σ) (hact σ) (hsep σ)
  let t_base : (K →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embK τ ↦
    letI := hModB embK.toRingHom
    (fderiv ℂ (fun v ↦ PointFn.ofSection (z_eig τ) (of ℂ)
      ((fibrePointEquiv (hp embK.toRingHom) ((u embK.toRingHom).expMap v)).left))
      0 (Pi.single (mark embK.toRingHom τ) 1))⁻¹
  have ht_base (embK : K →ₐ[ℚ] ℂ) (τ : P.Φ s) : t_base embK τ ≠ 0 := (hcf embK.toRingHom).1 τ
  have h_per_K (σ : K →+* ℂ) :
      IsPeriodDatum M_stage.principal.group z_eig σ
        (Matrix.diagonal (t_base (RingHom.equivRatAlgHom K ℂ σ))) 1 :=
    (hcf σ).2.1
  -- Host-variety Node (S) + unconditional `M_stage.exists_generator_lieLattice` (`h_cyc`)!
  obtain ⟨e₁, he₁⟩ := P.exists_complex_powObj_stableProductIso s hN hN_par u₀ hu₀_smul hu₀_L
  obtain ⟨e₂, he₂, -⟩ :=
    New.exists_powObj_congr e_F (Module.finrank P.F (P.E s) * classNumber P.F - 1)
  have hAdd_ε : New.IsAdditive (e₁ ≪≫ e₂).hom :=
    inferInstanceAs (New.IsAdditive (e₁.hom ≫ e₂.hom))
  have h_cyc (Q : Ideal (𝓞 K)) (hQ : Q.IsMaximal) :=
    M_stage.exists_generator_lieLattice emb hz_eig (fun _ ↦ rfl) Q
  obtain ⟨L, hNFL, hKL, hT⟩ :=
    exists_primitive_detHeight_of_periodData_and_cyclicLie P s M emb hemb e_cm hsm
      (classNumber_pos P.F) (e₁ ≪≫ e₂) M_stage.action hz_eig (fun _ ↦ rfl) ht_base h_per_K h_cyc
  refine ⟨V, z_eig, hz_eig, L, hNFL, hKL, fun T hNFT hNormT hLT ↦ ?_⟩
  let := (IntermediateField.inclusion (hKL.trans hLT)).toAlgebra
  intro A_T hAddT hModT p_bc h_bc
  obtain ⟨β, V', hV', u_sc, hβ0, ht_prim, hz', h_per_T, hprim_sc, hμ_det⟩ :=
    hT T hLT A_T hModT p_bc h_bc
  refine ⟨β, V', hV', u_sc, hβ0, ht_prim, hz', h_per_T, hprim_sc, hμ_det, fun h_cocycle τ ↦ ?_⟩
  have hμ_const := ERH.MarkedCMScaleConstancy.avgOverComplexEmbs_const_of_polarized_isogeny_cocycle
    P s (fun τ' ↦ (IntermediateField.inclusion (hKL.trans hLT)).toRingHom.comp (emb τ'))
    _ ht_prim h_cocycle
  exact avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight P s M hAvg
    _ hμ_const hμ_det τ

/-- **Host-variety-free `IntegralCMStage` Lane Heights `hμ_det` + `hμ_avg` Assembly:**
instantiates the host variety `A_F` directly with `ERH.BottomCMModel.bottomCMVariety P`
(`BottomCMModelConstruction.bottomCMVariety_spec`), dropping the entire 8-binder host-variety
package `(A_F, κ, N, hN, hN_par, u₀, hu₀_smul, hu₀_L)`! Only ONE additive isomorphism
`e_F : bottomCMVariety P ≅ (M.A P.vacuumBottomCMType)_ℂ`, `M_stage : IntegralCMStage P s K`, and
per-embedding conjugate Fock uniformisations remain. -/
theorem exists_eigenChart_and_primitive_avg_of_integralCMStage_of_bottomCMVariety
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M.height)
    (e_F : ERH.BottomCMModel.bottomCMVariety P ≅
      (Over.pullback (complexBase (M.embK P.vacuumBottomCMType))).obj
        (M.A P.vacuumBottomCMType))
    [New.IsAdditive e_F.hom]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (M_stage : ERH.VacuumDescent.CubicalFibreModel.IntegralCMStage P s K)
    (emb : P.Φ s → (P.E s →+* K)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    (e_cm : P.cmVariety s ≅
      (Over.pullback (complexBase K.val.toRingHom)).obj M_stage.principal.group)
    [New.IsAdditive e_cm.hom]
    (E_fib : (K →+* ℂ) → Type) [∀ σ, Field (E_fib σ)] [∀ σ, CMType (E_fib σ)]
    [∀ σ, WeilData (E_fib σ)]
    (B : (K →+* ℂ) → Over (Spec (of ℂ))) [∀ σ, New.AddObj (B σ)]
    (hModB : ∀ σ, New.ModuleObj (𝓞 (P.E s)) (B σ))
    (p : ∀ σ : K →+* ℂ, (Over.map (complexBase σ)).obj (B σ) ⟶ M_stage.principal.group)
    (hp : ∀ σ : K →+* ℂ, letI := M_stage.action; letI := hModB σ
      New.IsGroupBaseChange (complexBase σ) (R := 𝓞 (P.E s)) (p σ))
    (u : ∀ σ : K →+* ℂ, New.Uniformisation (B σ) (InfinitePlace (E_fib σ) × Unit → ℂ))
    (hlat : ∀ σ : K →+* ℂ, (u σ).lattice = New.realLattice (E_fib σ) Unit)
    (mark : ∀ σ : K →+* ℂ, P.Φ s ≃ InfinitePlace (E_fib σ) × Unit)
    (hact : ∀ (σ : K →+* ℂ) (a : 𝓞 (P.E s)) v, letI := hModB σ
      (u σ).expMap ((Matrix.diagonal fun q ↦ σ (emb ((mark σ).symm q) (a : P.E s))).mulVec v) =
        a • (u σ).expMap v) :
    ∃ (V : M_stage.principal.group.left.Opens) (z : P.Φ s → Γ(M_stage.principal.group.left, V))
      (_ : letI := M_stage.action; New.IsLieChart M_stage.principal.group (genericBase K) V z
        (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ emb τ (a : P.E s)))
      (L : IntermediateField ℚ ℂ) (_ : NumberField L) (hKL : K ≤ L),
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] [Normal ℚ T] (hLT : L ≤ T),
        letI := (IntermediateField.inclusion (hKL.trans hLT)).toAlgebra
        ∀ (A_T : Over (Spec (of (𝓞 T)))) [New.AddObj A_T] (hModT : New.ModuleObj (𝓞 (P.E s)) A_T)
          (p_bc : (Over.map (intBase K T)).obj A_T ⟶ M_stage.principal.group),
          (letI := M_stage.action; letI := hModT; IsGroupBaseChange (intBase K T) p_bc) →
        ∃ (β : P.Φ s → T) (V' : A_T.left.Opens) (hV : V' ≤ p_bc.left ⁻¹ᵁ V)
          (u_sc : P.Φ s → Γ(A_T.left, V')),
          let z' : P.Φ s → Γ(A_T.left, V') := scaleChart hV u_sc (pullChart p_bc z)
          let embT : P.Φ s → (P.E s →+* T) :=
            fun τ ↦ (IntermediateField.inclusion (hKL.trans hLT)).toRingHom.comp (emb τ)
          let t_base : (K →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embK τ ↦
            letI := M_stage.action; letI := hModB embK.toRingHom
            (fderiv ℂ (fun v ↦ PointFn.ofSection (z τ) (of ℂ)
              ((fibrePointEquiv (hp embK.toRingHom) ((u embK.toRingHom).expMap v)).left))
              0 (Pi.single (mark embK.toRingHom τ) 1))⁻¹
          let t_prim : (T →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embT' τ ↦
            embT' (β τ) * t_base (embT'.comp (IntermediateField.inclusion (hKL.trans hLT))) τ
          (∀ τ, β τ ≠ 0) ∧
          (∀ embT' τ, t_prim embT' τ ≠ 0) ∧
          (letI := hModT; New.IsLieChart A_T (genericBase T) V' z'
            (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ embT τ (a : P.E s))) ∧
          (∀ σ : T →+* ℂ,
            IsPeriodDatum A_T z' σ (Matrix.diagonal (t_prim (RingHom.equivRatAlgHom T ℂ σ))) 1) ∧
          (∀ (τ : P.Φ s) (c : T), c • (Pi.single τ 1 : P.Φ s → T) ∈ lieLattice A_T z' ↔
            IsIntegral ℤ c) ∧
          (∑ τ : P.Φ s, New.avgOverComplexEmbs T (fun embT' ↦ Real.log (‖t_prim embT' τ‖ ^ 2)) =
            2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
              stageDiscrCorrection P s) ∧
          ((∀ (τ₁ τ₂ : P.Φ s) (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ),
              P.placePerm s σ hσ τ₁ = τ₂ →
              ∃ (𝔨 : Ideal (𝓞 (P.E s))) (r : P.E s) (c : 𝓞 T),
                𝔨 ≠ ⊥ ∧ r ≠ 0 ∧ |(Algebra.norm ℚ r : ℝ)| = (𝔨.absNorm : ℝ) ^ 2 ∧
                Ideal.span {c} = Ideal.map (New.Arakelov.ringOfIntegersMap (embT τ₂)) 𝔨 ∧
                ∀ η : T →ₐ[ℚ] ℂ,
                  ‖t_prim (η.comp
                    (ERH.MarkedCMScaleConstancy.restrictRingEquivToNormal T σ).toAlgHom) τ₁‖ ^ 2 =
                    (‖η (embT τ₂ r)‖ / ‖η (c : T)‖ ^ 2) * ‖t_prim η τ₂‖ ^ 2) →
            ∀ τ : P.Φ s,
              New.avgOverComplexEmbs T (fun embT' ↦ Real.log (‖t_prim embT' τ‖ ^ 2)) =
                -Real.log (P.bigOmega s)) := by
  obtain ⟨hN, hN_par, -, hu₀_smul, hu₀_L⟩ := ERH.BottomCMModel.bottomCMVariety_spec P
  exact exists_eigenChart_and_primitive_avg_of_integralCMStage P s M hAvg hN hN_par
    (ERH.BottomCMModel.bottomCMUniformisation P) hu₀_smul hu₀_L e_F M_stage emb hemb e_cm
    E_fib B hModB p hp u hlat mark hact

end ERH.MarkedCotangent
