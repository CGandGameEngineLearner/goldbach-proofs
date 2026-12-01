import Lib.CM.Colmez.ProductChart
import Lib.CM.Colmez.FundamentalDomainSum
import Lib.CM.Colmez.PeriodDatumExists
import Lib.CM.Colmez.IsogenyPeriods
import Lib.Shimura.AbelianScheme.Pairings

/-!
# The period datum of a product of group schemes

Let `A`, `B` be commutative group schemes over `Spec 𝓞 K`, proper and with projective embeddings,
with charts `z_A`, `z_B` at the origins of the generic fibres. If `(P_A, κ_A)` is a period datum
of `(A, z_A)` at the embedding `σ` and `(P_B, κ_B)` one of `(B, z_B)`
(`New.Arakelov.IsPeriodDatum`),
then the block matrix `diag(P_A, P_B)` and the `κ > 0` with
`κ ^ (g_A + g_B) = κ_A ^ g_A * κ_B ^ g_B` form a period datum of the product `A ⊗ B` in the chart
`prodChart z_A z_B` (`IsPeriodDatum.prod`).

The uniformising family is `v ↦ (e_A (v ∘ inl), e_B (v ∘ inr))` (`prodFamily`); its kernel is the
product lattice (`New.Colmez.sumLattice`), with fundamental domain the product of the domains
and covolume the product of the covolumes. It is holomorphic because the two projections separate
the points of the product (`New.HasGermAt.of_jointly_mono`).

Use: the product formula `h(A × B) = h(A) + h(B)` for the Faltings height (erh-14's
`deg_ofPeriods_prodLattice`).
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField MeasureTheory MonoidalCategory
  CartesianMonoidalCategory New.Colmez Topology

variable {K : Type} [Field K] [NumberField K] {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
  {ιA ιB : Type} [Fintype ιA] [Fintype ιB]

section Family

variable {T : Over (Spec (of (𝓞 K)))}

/-- The family `v ↦ (e_A (v ∘ inl), e_B (v ∘ inr))` of points of the product. -/
def prodFamily (eA : (ιA → ℂ) →+ (T ⟶ A)) (eB : (ιB → ℂ) →+ (T ⟶ B)) :
    (ιA ⊕ ιB → ℂ) →+ (T ⟶ A ⊗ B) where
  toFun v := lift (eA (v ∘ Sum.inl)) (eB (v ∘ Sum.inr))
  map_zero' := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, AddMonObj.zero_comp]
      exact map_zero eA
    · rw [lift_snd, AddMonObj.zero_comp]
      exact map_zero eB
  map_add' v w := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, AddMonObj.add_comp, lift_fst, lift_fst]
      exact map_add eA _ _
    · rw [lift_snd, AddMonObj.add_comp, lift_snd, lift_snd]
      exact map_add eB _ _

variable (eA : (ιA → ℂ) →+ (T ⟶ A)) (eB : (ιB → ℂ) →+ (T ⟶ B))

omit [NumberField K] [Fintype ιA] [Fintype ιB] in
@[simp]
lemma prodFamily_fst (v : ιA ⊕ ιB → ℂ) : prodFamily eA eB v ≫ fst A B = eA (v ∘ Sum.inl) :=
  lift_fst _ _

omit [NumberField K] [Fintype ιA] [Fintype ιB] in
@[simp]
lemma prodFamily_snd (v : ιA ⊕ ιB → ℂ) : prodFamily eA eB v ≫ snd A B = eB (v ∘ Sum.inr) :=
  lift_snd _ _

omit [NumberField K] [Fintype ιA] [Fintype ιB] in
/-- The kernel of the product family is the product of the kernels. -/
lemma prodFamily_eq_zero_iff (v : ιA ⊕ ιB → ℂ) :
    prodFamily eA eB v = 0 ↔ eA (v ∘ Sum.inl) = 0 ∧ eB (v ∘ Sum.inr) = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← prodFamily_fst eA eB, h, AddMonObj.zero_comp]
    · rw [← prodFamily_snd eA eB, h, AddMonObj.zero_comp]
  · rintro ⟨hA, hB⟩
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [prodFamily_fst, hA, AddMonObj.zero_comp]
    · rw [prodFamily_snd, hB, AddMonObj.zero_comp]

omit [NumberField K] [Fintype ιA] [Fintype ιB] in
/-- The product family is surjective if both families are. -/
lemma prodFamily_surjective (hA : Function.Surjective eA) (hB : Function.Surjective eB) :
    Function.Surjective (prodFamily eA eB) := by
  intro x
  obtain ⟨a, ha⟩ := hA (x ≫ fst A B)
  obtain ⟨b, hb⟩ := hB (x ≫ snd A B)
  refine ⟨Sum.elim a b, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · rw [prodFamily_fst, Sum.elim_comp_inl, ha]
  · rw [prodFamily_snd, Sum.elim_comp_inr, hb]

end Family

/-- Restriction of a vector of `ℂ^(ι_A ⊕ ι_B)` to the first block, as a continuous linear map. -/
def restrictInl : (ιA ⊕ ιB → ℂ) →L[ℂ] (ιA → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Sum.inl i)

/-- Restriction of a vector of `ℂ^(ι_A ⊕ ι_B)` to the second block, as a continuous linear map. -/
def restrictInr : (ιA ⊕ ιB → ℂ) →L[ℂ] (ιB → ℂ) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (Sum.inr j)

omit [Fintype ιA] [Fintype ιB] in
@[simp]
lemma restrictInl_apply (v : ιA ⊕ ιB → ℂ) : restrictInl v = v ∘ Sum.inl := rfl

omit [Fintype ιA] [Fintype ιB] in
@[simp]
lemma restrictInr_apply (v : ιA ⊕ ιB → ℂ) : restrictInr v = v ∘ Sum.inr := rfl

omit [Fintype ιA] [Fintype ιB] in
/-- The product lattice of two discrete lattices is discrete. -/
lemma discreteTopology_sumLattice {ΛA : Submodule ℤ (ιA → ℂ)} {ΛB : Submodule ℤ (ιB → ℂ)}
    (hA : DiscreteTopology ΛA) (hB : DiscreteTopology ΛB) :
    DiscreteTopology (sumLattice ΛA ΛB) := by
  let f : sumLattice ΛA ΛB → ΛA × ΛB := fun v ↦
    (⟨(v : ιA ⊕ ιB → ℂ) ∘ Sum.inl, (mem_sumLattice.1 v.2).1⟩,
      ⟨(v : ιA ⊕ ιB → ℂ) ∘ Sum.inr, (mem_sumLattice.1 v.2).2⟩)
  have hf_cont : Continuous f := by
    refine Continuous.prodMk ?_ ?_
    · exact Continuous.subtype_mk
        ((restrictInl (ιA := ιA) (ιB := ιB)).continuous.comp continuous_subtype_val) _
    · exact Continuous.subtype_mk
        ((restrictInr (ιA := ιA) (ιB := ιB)).continuous.comp continuous_subtype_val) _
  have hf_inj : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    funext k
    rcases k with i | j
    · exact congrFun (congrArg (fun p : ΛA × ΛB ↦ (p.1 : ιA → ℂ)) h) i
    · exact congrFun (congrArg (fun p : ΛA × ΛB ↦ (p.2 : ιB → ℂ)) h) j
  exact DiscreteTopology.of_continuous_injective hf_cont hf_inj

variable {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B]
  {VA : A.left.Opens} {VB : B.left.Opens} {zA : ιA → Γ(A.left, VA)} {zB : ιB → Γ(B.left, VB)}
  {mA : O → Matrix ιA ιA (of K)} {mB : O → Matrix ιB ιB (of K)}

omit [NumberField K] in
/-- The product family is holomorphic where the two families are: the two projections separate
the points of the product. -/
lemma holomorphicAt_prodFamily [IsProper A.hom] [IsProper B.hom]
    (hembA : Variety.HasProjEmbedding A.hom) (hembB : Variety.HasProjEmbedding B.hom) {σ : K →+* ℂ}
    (eA : (ιA → ℂ) →+ (Over.mk (complexBase σ) ⟶ A))
    (eB : (ιB → ℂ) →+ (Over.mk (complexBase σ) ⟶ B)) (w : ιA ⊕ ιB → ℂ)
    (hA : HolomorphicAt (fun v ↦ (eA v).left) (w ∘ Sum.inl))
    (hB : HolomorphicAt (fun v ↦ (eB v).left) (w ∘ Sum.inr)) :
    HolomorphicAt (fun v ↦ (prodFamily eA eB v).left) w := by
  let Z : Bool → Over (Spec (of (𝓞 K))) := fun l ↦ cond l A B
  let π : ∀ l : Bool, A ⊗ B ⟶ Z l := fun l ↦
    match l with
    | true => fst A B
    | false => snd A B
  have h_emb : ∀ l : Bool, Variety.HasProjEmbedding (Z l).hom := fun l ↦
    match l with
    | true => hembA
    | false => hembB
  refine HasGermAt.of_jointly_mono (ι := Bool) (Z := Z) π ?_ (b := complexBase σ) ?_
    fun v ↦ Over.w (prodFamily eA eB v)
  · intro C x y h
    exact CartesianMonoidalCategory.hom_ext _ _ (h true) (h false)
  · intro l
    match l with
    | true =>
      have h := HolomorphicAt.comp (g := (restrictInl : (ιA ⊕ ιB → ℂ) →L[ℂ] (ιA → ℂ))) (v₀ := w)
        hA (ContinuousLinearMap.analyticAt _ _)
      have h_fun : (fun v ↦ (prodFamily eA eB v).left ≫ (fst A B).left) =
          fun v ↦ (eA ((restrictInl : (ιA ⊕ ιB → ℂ) →L[ℂ] _) v)).left :=
        funext fun v ↦ congrArg CommaMorphism.left (prodFamily_fst eA eB v)
      exact (congrArg (fun φ ↦ HolomorphicAt φ w) h_fun).mpr h
    | false =>
      have h := HolomorphicAt.comp (g := (restrictInr : (ιA ⊕ ιB → ℂ) →L[ℂ] (ιB → ℂ))) (v₀ := w)
        hB (ContinuousLinearMap.analyticAt _ _)
      have h_fun : (fun v ↦ (prodFamily eA eB v).left ≫ (snd A B).left) =
          fun v ↦ (eB ((restrictInr : (ιA ⊕ ιB → ℂ) →L[ℂ] _) v)).left :=
        funext fun v ↦ congrArg CommaMorphism.left (prodFamily_snd eA eB v)
      exact (congrArg (fun φ ↦ HolomorphicAt φ w) h_fun).mpr h

/-- **The period datum of a product.** If `(P_A, κ_A)` is a period datum of `(A, z_A)` at `σ` and
`(P_B, κ_B)` one of `(B, z_B)`, with `κ_A, κ_B > 0`, then `diag(P_A, P_B)` and the `κ > 0` with
`κ ^ (g_A + g_B) = κ_A ^ g_A * κ_B ^ g_B` form a period datum of `A ⊗ B` in the chart
`prodChart z_A z_B`. -/
theorem IsPeriodDatum.prod (hzA : IsLieChart A (genericBase K) VA zA mA)
    (hzB : IsLieChart B (genericBase K) VB zB mB) [IsProper A.hom] [IsProper B.hom]
    (hembA : Variety.HasProjEmbedding A.hom) (hembB : Variety.HasProjEmbedding B.hom)
    {σ : K →+* ℂ} {PA : Matrix ιA ιA ℂ} {PB : Matrix ιB ιB ℂ} {κA κB : ℝ}
    (hA : IsPeriodDatum A zA σ PA κA) (hB : IsPeriodDatum B zB σ PB κB)
    (hκA : 0 < κA) (hκB : 0 < κB) :
    ∃ κ : ℝ, 0 < κ ∧
      κ ^ (Fintype.card ιA + Fintype.card ιB) = κA ^ Fintype.card ιA * κB ^ Fintype.card ιB ∧
      IsPeriodDatum (A ⊗ B) (prodChart zA zB) σ (Matrix.fromBlocks PA 0 0 PB) κ := by
  obtain ⟨eA, ΛA, DA, hkerA, hsurjA, hholA, hDA, hκA_eq, hderA, hdiscA, hunivA⟩ := hA
  obtain ⟨eB, ΛB, DB, hkerB, hsurjB, hholB, hDB, hκB_eq, hderB, hdiscB, hunivB⟩ := hB
  -- the covolumes are positive, because `κ_A`, `κ_B` are
  have hvA : 0 < (volume DA).toReal := by
    by_contra h
    have h0 : (volume DA).toReal = 0 := le_antisymm (not_lt.1 h) ENNReal.toReal_nonneg
    rw [h0, div_zero] at hκA_eq
    exact (pow_pos hκA _).ne' hκA_eq
  have hvB : 0 < (volume DB).toReal := by
    by_contra h
    have h0 : (volume DB).toReal = 0 := le_antisymm (not_lt.1 h) ENNReal.toReal_nonneg
    rw [h0, div_zero] at hκB_eq
    exact (pow_pos hκB _).ne' hκB_eq
  have hD := isAddFundamentalDomain_sumLattice hDA hDB
  have hvol : (volume (sumDomain DA DB)).toReal = (volume DA).toReal * (volume DB).toReal := by
    rw [volume_sumDomain hDA.nullMeasurableSet hDB.nullMeasurableSet, ENNReal.toReal_mul]
  obtain ⟨κ, hκ, hκ_eq⟩ :=
    exists_pow_eq_pi_pow_div_volume hD (by rw [hvol]; exact mul_pos hvA hvB)
  -- the two projections of the family
  have h_fst (v : ιA ⊕ ιB → ℂ) :
      (prodFamily eA eB v).left ≫ (fst A B).left = (eA (v ∘ Sum.inl)).left :=
    congrArg CommaMorphism.left (prodFamily_fst eA eB v)
  have h_snd (v : ιA ⊕ ιB → ℂ) :
      (prodFamily eA eB v).left ≫ (snd A B).left = (eB (v ∘ Sum.inr)).left :=
    congrArg CommaMorphism.left (prodFamily_snd eA eB v)
  have h_hol (w : ιA ⊕ ιB → ℂ) : HolomorphicAt (fun v ↦ (prodFamily eA eB v).left) w :=
    holomorphicAt_prodFamily hembA hembB eA eB w (hholA _) (hholB _)
  refine ⟨κ, hκ, ?_, prodFamily eA eB, sumLattice ΛA ΛB, sumDomain DA DB, ?_, ?_, h_hol, hD,
    hκ_eq, ?_, discreteTopology_sumLattice hdiscA hdiscB, ?_⟩
  · rw [← Fintype.card_sum, hκ_eq, hvol, hκA_eq, hκB_eq, Fintype.card_sum, pow_add]
    field_simp
  · intro w
    rw [prodFamily_eq_zero_iff, hkerA, hkerB]
    exact mem_sumLattice.symm
  · exact prodFamily_surjective eA eB hsurjA hsurjB
  · -- the derivative clause: near `0` the coordinates of the product chart along the family are
    -- the coordinates of the factors along the two families
    intro w k
    have h_zeroA : LandsIn (eA 0).left VA := by
      rw [map_zero]
      exact hzA.zero_landsIn (specMap_comp_genericBase σ)
    have h_zeroB : LandsIn (eB 0).left VB := by
      rw [map_zero]
      exact hzB.zero_landsIn (specMap_comp_genericBase σ)
    have h_zero : LandsIn (prodFamily eA eB 0).left (prodOpen VA VB) := by
      rw [landsIn_prodOpen_iff, h_fst, h_snd]
      exact ⟨h_zeroA, h_zeroB⟩
    have h_near : ∀ᶠ v in 𝓝 (0 : ιA ⊕ ιB → ℂ),
        LandsIn (prodFamily eA eB v).left (prodOpen VA VB) :=
      (h_hol 0 (PointFn.isRegularOn_ofSection (0 : Γ((A ⊗ B).left, prodOpen VA VB))) h_zero).1
    rcases k with i | j
    · have h_eq : (fun v ↦ PointFn.ofSection (prodChart zA zB (Sum.inl i)) (of ℂ)
          (prodFamily eA eB v).left) =ᶠ[𝓝 0]
          (fun u ↦ PointFn.ofSection (zA i) (of ℂ) (eA u).left) ∘
            (restrictInl : (ιA ⊕ ιB → ℂ) →L[ℂ] (ιA → ℂ)) := by
        filter_upwards [h_near] with v hv
        rw [ofSection_prodChart_inl zA zB hv i, h_fst]
        rfl
      have h_diff : DifferentiableAt ℂ (fun u ↦ PointFn.ofSection (zA i) (of ℂ) (eA u).left)
          ((restrictInl : (ιA ⊕ ιB → ℂ) →L[ℂ] (ιA → ℂ)) 0) := by
        rw [map_zero]
        exact (hholA 0 (PointFn.isRegularOn_ofSection (zA i)) h_zeroA).2.differentiableAt
      have h_vec : (restrictInl : (ιA ⊕ ιB → ℂ) →L[ℂ] (ιA → ℂ))
          ((Matrix.fromBlocks PA 0 0 PB).mulVec w) = PA.mulVec (w ∘ Sum.inl) := by
        conv_lhs => rw [← Sum.elim_comp_inl_inr w, Matrix.fromBlocks_mulVec]
        simp
      rw [h_eq.fderiv_eq, fderiv_comp _ h_diff (ContinuousLinearMap.differentiableAt _),
        ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, h_vec, map_zero]
      exact hderA (w ∘ Sum.inl) i
    · have h_eq : (fun v ↦ PointFn.ofSection (prodChart zA zB (Sum.inr j)) (of ℂ)
          (prodFamily eA eB v).left) =ᶠ[𝓝 0]
          (fun u ↦ PointFn.ofSection (zB j) (of ℂ) (eB u).left) ∘
            (restrictInr : (ιA ⊕ ιB → ℂ) →L[ℂ] (ιB → ℂ)) := by
        filter_upwards [h_near] with v hv
        rw [ofSection_prodChart_inr zA zB hv j, h_snd]
        rfl
      have h_diff : DifferentiableAt ℂ (fun u ↦ PointFn.ofSection (zB j) (of ℂ) (eB u).left)
          ((restrictInr : (ιA ⊕ ιB → ℂ) →L[ℂ] (ιB → ℂ)) 0) := by
        rw [map_zero]
        exact (hholB 0 (PointFn.isRegularOn_ofSection (zB j)) h_zeroB).2.differentiableAt
      have h_vec : (restrictInr : (ιA ⊕ ιB → ℂ) →L[ℂ] (ιB → ℂ))
          ((Matrix.fromBlocks PA 0 0 PB).mulVec w) = PB.mulVec (w ∘ Sum.inr) := by
        conv_lhs => rw [← Sum.elim_comp_inl_inr w, Matrix.fromBlocks_mulVec]
        simp
      rw [h_eq.fderiv_eq, fderiv_comp _ h_diff (ContinuousLinearMap.differentiableAt _),
        ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, h_vec, map_zero]
      exact hderB (w ∘ Sum.inr) j
  · -- universality, componentwise
    intro W _ γ hγ
    obtain ⟨FA, hFA⟩ := hunivA ((compHom (fst A B)).comp γ) (hγ.comp_hom (fst A B).left)
    obtain ⟨FB, hFB⟩ := hunivB ((compHom (snd A B)).comp γ) (hγ.comp_hom (snd A B).left)
    refine ⟨ContinuousLinearMap.pi (Sum.elim (fun i ↦ (ContinuousLinearMap.proj i).comp FA)
      (fun j ↦ (ContinuousLinearMap.proj j).comp FB)),
      fun v ↦ CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · rw [prodFamily_fst]
      exact hFA v
    · rw [prodFamily_snd]
      exact hFB v

end New.Arakelov
