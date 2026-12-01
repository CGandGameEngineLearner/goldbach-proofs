import Lib.CM.Colmez.FaltingsHeightFunction

/-!
# The Faltings height and reindexing of charts

For a chart `z : ι → Γ(A, V)` at the origin of the generic fibre of a commutative group scheme
`A` over `Spec 𝓞 K` and a bijection `e : ι' ≃ ι`, the reindexed functions `z ∘ e` are a chart
(`IsLieChart.reindex`), the Lie lattice in the chart `z ∘ e` is the image of the Lie lattice
under `c ↦ c ∘ e` (`lieLattice_reindex`), a period datum `(P, κ)` gives the period datum
`(P.submatrix e e, κ)` (`IsPeriodDatum.reindex`: the uniformising space `ℂ^ι` is reindexed, a
measure-preserving operation), and the degree is unchanged (`deg_ofPeriods_reindex`). Hence a
Faltings height in the chart `z` is a Faltings height in the chart `z ∘ e`
(`IsFaltingsHeight.reindex`), and `faltingsHeight A` is the Faltings height of a smooth `A` in
every chart indexed by any finite type (`faltingsHeight_eq_of_fintype`).
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField MeasureTheory Matrix

section Chart

variable {S X : Scheme} {ι ι' : Type}

/-- Étale coordinates stay étale coordinates after reindexing. -/
lemma _root_.New.IsEtaleChart.reindex {f : X ⟶ S} {V : X.Opens} {z : ι → Γ(X, V)}
    (hz : IsEtaleChart f V z) (e : ι' ≃ ι) : IsEtaleChart f V (z ∘ e) := by
  intro C D ψ _ t x l hx hw hl
  have h := hz x (l ∘ e.symm) hx hw (by
    funext i
    have := congrFun hl (e.symm i)
    simpa using this)
  refine (existsUnique_congr fun y ↦ and_congr_right fun _ ↦ ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩).1 h
  · funext i
    have := congrFun h1 (e i)
    simpa using this
  · funext i
    have := congrFun h1 (e.symm i)
    simpa using this

variable {A : Over S} [AddObj A] {O : Type} [Ring O] [ModuleObj O A] [Fintype ι] [Fintype ι']
  [DecidableEq ι] [DecidableEq ι'] {B : CommRingCat} {s : Spec B ⟶ S} {V : A.left.Opens}
  {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι B}

omit [DecidableEq ι] [DecidableEq ι'] in
/-- **A chart at the origin stays a chart after reindexing.** -/
theorem _root_.New.IsLieChart.reindex (hz : IsLieChart A s V z m) (e : ι' ≃ ι) :
    IsLieChart A s V (z ∘ e) (fun a ↦ (m a).submatrix e e) := by
  refine IsLieChart.of_isEtaleChart (hz.isEtaleChart.reindex e)
    (fun C φ t ht ↦ hz.zero_landsIn ht) (fun C φ t ht D ψ _ y hy a ↦ ?_)
    (fun C φ t ht D ψ _ y x hy hx ↦ ?_)
  · have h1 (y : Over.mk t ⟶ A) : tangentCoords (z ∘ e) y = tangentCoords z y ∘ e := rfl
    rw [h1, h1, hz.tangentCoords_smul ht hy a, ← Matrix.submatrix_map,
      Matrix.submatrix_mulVec_equiv]
    congr 2
    funext i
    simp
  · have h1 (y : Over.mk t ⟶ A) : tangentCoords (z ∘ e) y = tangentCoords z y ∘ e := rfl
    rw [h1, h1, h1, hz.tangentCoords_add ht hy hx]
    rfl

end Chart

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] {V : A.left.Opens}
  {z : ι → Γ(A.left, V)}

omit [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] in
/-- **The Lie lattice in a reindexed chart.** -/
lemma lieLattice_reindex (e : ι' ≃ ι) :
    lieLattice A (z ∘ e) =
      (lieLattice A z).map
        ((LinearEquiv.funCongrLeft K K e : (ι → K) →ₗ[K] (ι' → K)).restrictScalars (𝓞 K)) := by
  unfold lieLattice
  rw [Submodule.map_span]
  congr 1
  ext c
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨lieCoords A z y, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, rfl⟩

/-- **The degree for a period family is invariant under reindexing.** -/
lemma deg_ofPeriods_reindex (P : (K →+* ℂ) → Matrix ι ι ℂ) (hP : ∀ σ, (P σ).det ≠ 0)
    (κ : (K →+* ℂ) → ℝ) (hκ : ∀ σ, 0 < κ σ) (e : ι' ≃ ι)
    (hP' : ∀ σ, ((P σ).submatrix e e).det ≠ 0) {E : Submodule (𝓞 K) (ι → K)} (hE : E.FG) :
    deg (HermFam.ofPeriods (fun σ ↦ (P σ).submatrix e e) hP' κ hκ)
        (E.map ((LinearEquiv.funCongrLeft K K e : (ι → K) →ₗ[K] (ι' → K)).restrictScalars
          (𝓞 K))) = deg (HermFam.ofPeriods P hP κ hκ) E := by
  rw [← deg_comap_equiv (HermFam.ofPeriods (fun σ ↦ (P σ).submatrix e e) hP' κ hκ)
    (LinearEquiv.funCongrLeft K K e) hE]
  congr 1
  refine HermFam.ext_form ?_
  funext σ x y
  have h_vec (w : ι → K) : (P σ).submatrix e e *ᵥ (σ ∘ (w ∘ e)) = (P σ *ᵥ (σ ∘ w)) ∘ e := by
    rw [Matrix.submatrix_mulVec_equiv]
    congr 2
    funext i
    simp
  change (κ σ : ℂ) * (star ((P σ).submatrix e e *ᵥ (σ ∘ (x ∘ e))) ⬝ᵥ
    ((P σ).submatrix e e *ᵥ (σ ∘ (y ∘ e)))) = (κ σ : ℂ) * (star (P σ *ᵥ (σ ∘ x)) ⬝ᵥ
      (P σ *ᵥ (σ ∘ y)))
  rw [h_vec, h_vec]
  congr 1
  simp only [dotProduct, Pi.star_apply, Function.comp_apply]
  exact Equiv.sum_comp e fun i ↦ star ((P σ *ᵥ (σ ∘ x)) i) * (P σ *ᵥ (σ ∘ y)) i

/-- The reindexing of the uniformising space, `v ↦ v ∘ e.symm`. -/
def reindexCLE (e : ι' ≃ ι) : (ι' → ℂ) ≃L[ℂ] (ι → ℂ) :=
  (LinearEquiv.funCongrLeft ℂ ℂ e.symm).toContinuousLinearEquiv

omit [Fintype ι] [DecidableEq ι] [DecidableEq ι'] in
@[simp] lemma reindexCLE_apply (e : ι' ≃ ι) (v : ι' → ℂ) : reindexCLE e v = v ∘ e.symm := rfl

omit [DecidableEq ι] [DecidableEq ι'] in
/-- Reindexing preserves the Lebesgue measure of `ℂ^ι`. -/
lemma measurePreserving_reindexCLE (e : ι' ≃ ι) :
    MeasurePreserving (reindexCLE e) (volume : Measure (ι' → ℂ)) volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℂ) e
  have h_eq : (reindexCLE e : (ι' → ℂ) → (ι → ℂ)) =
      MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℂ) e := by
    funext v i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [h_eq]
  exact h

omit [NumberField K] [DecidableEq ι] [DecidableEq ι'] in
/-- **A period datum in a reindexed chart.** -/
theorem IsPeriodDatum.reindex {σ : K →+* ℂ} {P : Matrix ι ι ℂ} {κ : ℝ}
    (h : IsPeriodDatum A z σ P κ) (e : ι' ≃ ι) :
    IsPeriodDatum A (z ∘ e) σ (P.submatrix e e) κ := by
  obtain ⟨𝔢, Λ, D, h_ker, h_surj, h_hol, h_fund, h_κ, h_der, h_disc, h_univ⟩ := h
  obtain ⟨R, hR⟩ : ∃ R : (ι' → ℂ) ≃L[ℂ] (ι → ℂ), ∀ v, R v = v ∘ e.symm :=
    ⟨reindexCLE e, fun _ ↦ rfl⟩
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ' : Submodule ℤ (ι' → ℂ), ∀ w, w ∈ Λ' ↔ R w ∈ Λ :=
    ⟨Λ.comap ((R : (ι' → ℂ) →ₗ[ℂ] (ι → ℂ)).restrictScalars ℤ), fun _ ↦ Iff.rfl⟩
  have h_mp : MeasurePreserving R (volume : Measure (ι' → ℂ)) volume := by
    have h_fun : (R : (ι' → ℂ) → (ι → ℂ)) = reindexCLE e := funext fun v ↦ hR v
    rw [h_fun]
    exact measurePreserving_reindexCLE e
  refine ⟨𝔢.comp (R : (ι' → ℂ) →+ (ι → ℂ)), Λ', R ⁻¹' D, fun w ↦ ?_, ?_, fun w ↦ ?_, ?_, ?_,
    fun w i ↦ ?_, ?_, fun {W} _ γ hγ ↦ ?_⟩
  · exact (h_ker (R w)).trans (hΛ' w).symm
  · exact h_surj.comp R.surjective
  · exact HolomorphicAt.comp (g := R) (h_hol (R w)) (R.analyticAt w)
  · -- the preimage of a fundamental domain
    let g : Λ.toAddSubgroup → Λ'.toAddSubgroup := fun x ↦
      ⟨R.symm x, (hΛ' _).2 (by simp)⟩
    have hg : Function.Bijective g := by
      refine ⟨fun a b hab ↦ ?_, fun b ↦ ⟨⟨R b, (hΛ' _).1 b.2⟩, ?_⟩⟩
      · exact Subtype.ext (R.symm.injective (congrArg Subtype.val hab))
      · exact Subtype.ext (R.symm_apply_apply _)
    exact h_fund.preimage_of_equiv h_mp.quasiMeasurePreserving hg fun x v ↦ by
      change R ((R.symm (x : ι → ℂ)) + v) = (x : ι → ℂ) + R v
      rw [map_add, R.apply_symm_apply]
  · rw [h_mp.measure_preimage h_fund.nullMeasurableSet, Fintype.card_congr e]
    exact h_κ
  · have h_vec : R ((P.submatrix e e).mulVec w) = P.mulVec (R w) := by
      funext j
      rw [hR, hR, Function.comp_apply, Matrix.submatrix_mulVec_equiv, Function.comp_apply,
        Equiv.apply_symm_apply]
    have h_chain : fderiv ℂ ((fun u ↦ PointFn.ofSection (z (e i)) (of ℂ) (𝔢 u).left) ∘ R) 0 =
        (fderiv ℂ (fun u ↦ PointFn.ofSection (z (e i)) (of ℂ) (𝔢 u).left) (R 0)).comp
          (R : (ι' → ℂ) →L[ℂ] (ι → ℂ)) := R.comp_right_fderiv
    change fderiv ℂ ((fun u ↦ PointFn.ofSection (z (e i)) (of ℂ) (𝔢 u).left) ∘ R) 0
      ((P.submatrix e e).mulVec w) = w i
    rw [h_chain, map_zero, ContinuousLinearMap.comp_apply]
    change fderiv ℂ (fun u ↦ PointFn.ofSection (z (e i)) (of ℂ) (𝔢 u).left) 0
      (R ((P.submatrix e e).mulVec w)) = w i
    rw [h_vec, h_der (R w) (e i), hR, Function.comp_apply, Equiv.symm_apply_apply]
  · -- the comap of a discrete lattice is discrete
    have h_mem (w : Λ') : R (w : ι' → ℂ) ∈ Λ := (hΛ' (w : ι' → ℂ)).1 w.2
    have hj_cont : Continuous fun w : Λ' ↦ (⟨R (w : ι' → ℂ), h_mem w⟩ : Λ) :=
      (R.continuous.comp continuous_subtype_val).subtype_mk h_mem
    have hj_inj : Function.Injective fun w : Λ' ↦ (⟨R (w : ι' → ℂ), h_mem w⟩ : Λ) :=
      fun a b hab ↦ Subtype.ext (R.injective (congrArg Subtype.val hab))
    exact DiscreteTopology.of_continuous_injective hj_cont hj_inj
  · obtain ⟨F, hF⟩ := h_univ γ hγ
    refine ⟨(R.symm : (ι → ℂ) →L[ℂ] (ι' → ℂ)).comp F, fun v ↦ ?_⟩
    change 𝔢 (R (R.symm (F v))) = γ v
    rw [R.apply_symm_apply, hF]

/-- **A Faltings height in a chart is a Faltings height in the reindexed chart.** -/
theorem IsFaltingsHeight.reindex {x : ℝ} (h : IsFaltingsHeight A z x)
    (hE : (lieLattice A z).FG) (e : ι' ≃ ι) : IsFaltingsHeight A (z ∘ e) x := by
  obtain ⟨P, hP, κ, hκ, h_per, rfl⟩ := h
  have hP' (σ : K →+* ℂ) : ((P σ).submatrix e e).det ≠ 0 := by
    rw [Matrix.det_submatrix_equiv_self]
    exact hP σ
  refine ⟨fun σ ↦ (P σ).submatrix e e, hP', κ, hκ, fun σ ↦ (h_per σ).reindex e, ?_⟩
  simp only [faltingsHeightInChart]
  rw [lieLattice_reindex, deg_ofPeriods_reindex P hP κ hκ e hP' hE]

/-- **The Faltings height in a chart indexed by any finite type.** For `A` smooth of some
relative dimension, a Faltings height of `A` computed in a chart indexed by a finite type `ι`
(with the action of `ℤ`) is `faltingsHeight A`. -/
theorem faltingsHeight_eq_of_fintype {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    {m : ℤ → Matrix ι ι (of K)} (hz : IsLieChart A (genericBase K) V z m) {x : ℝ}
    (hx : IsFaltingsHeight A z x) : faltingsHeight A = x :=
  faltingsHeight_eq hsm (hz.reindex (Fintype.equivFin ι).symm)
    (hx.reindex (lieLattice_fg hsm hz) (Fintype.equivFin ι).symm)

end New.Arakelov
