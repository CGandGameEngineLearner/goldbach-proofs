import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.RepAuto.BlockLocal
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.RepAuto.BlockUnipotent
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.Matrix

/-!
# Haar measure and determinants over a local field

We compute on product boxes for diagonal matrices. A transvection is conjugate
to its inverse, so any positive character kills it. This gives the change of
variables formula without an archimedean normalization or a choice of norm.
-/

noncomputable section

open MeasureTheory Measure ValuativeRel IsNonarchimedeanLocalField Matrix
open scoped Pointwise NNReal ENNReal

namespace LFInfra.RepAuto.BlockHaar

variable {K ι : Type*} [Field K] [DecidableEq ι] [Fintype ι]

/-- The coordinate action in the linear automorphism group. -/
def coord : GL ι K ≃* ((ι → K) ≃ₗ[K] (ι → K)) :=
  GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (ι → K))

theorem coord_apply (g : GL ι K) (v : ι → K) : coord g v = g.val *ᵥ v := rfl

/-- Every positive character takes the value one on each transvection,
including in characteristic two. -/
theorem transvection_char (χ : GL ι K →* ℝ≥0) (t : TransvectionStruct ι K)
    (u : GL ι K) (hu : u.val = t.toMatrix) : χ u = 1 := by
  let d (i : ι) : K := if i = t.i then -1 else 1
  have hd : diagonal d * diagonal d = 1 := by
    rw [diagonal_mul_diagonal]
    have h : (fun i => d i * d i) = fun _ => (1 : K) := by
      funext i
      by_cases hi : i = t.i <;> simp [d, hi]
    rw [h, diagonal_one]
  let D : GL ι K := ⟨diagonal d, diagonal d, hd, hd⟩
  have hinv : (u⁻¹).val = t.inv.toMatrix := by
    calc
      _ = (t.inv.toMatrix * t.toMatrix) * (u⁻¹).val := by rw [t.inv_mul, Matrix.one_mul]
      _ = _ := by rw [← hu, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have h : D * u = u⁻¹ * D := by
    apply Units.ext
    change diagonal d * u.val = (u⁻¹).val * diagonal d
    rw [hu, hinv]
    change diagonal d * (1 + single t.i t.j t.c) = (1 + single t.i t.j (-t.c)) * diagonal d
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
    congr 1
    ext i j
    rw [diagonal_mul, mul_diagonal, single_apply, single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      simp [d, t.hij.symm]
    · simp
  have hχ := congrArg χ h
  rw [map_mul, map_mul, mul_comm _ (χ D)] at hχ
  have hu' := mul_left_cancel₀ ((Group.isUnit D).map χ).ne_zero hχ
  have h1 : χ u * χ u = 1 := by
    calc
      _ = χ u * χ u⁻¹ := congrArg (χ u * ·) hu'
      _ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  apply NNReal.eq
  apply (mul_self_inj_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).mp
  rw [← NNReal.coe_mul, h1, NNReal.coe_one, one_mul]

theorem char_det_of_diagonal (χ : GL ι K →* ℝ≥0) (ψ : Kˣ →* ℝ≥0)
    (h : ∀ (d : ι → K) (g : GL ι K), g.val = diagonal d → χ g = ψ (GeneralLinearGroup.det g))
    (g : GL ι K) : χ g = ψ (GeneralLinearGroup.det g) := by
  let P (A : Matrix ι ι K) := ∀ u : GL ι K, u.val = A → χ u = ψ (GeneralLinearGroup.det u)
  have hg : g.val.det ≠ 0 := (GeneralLinearGroup.det g).ne_zero
  suffices P g.val from this g rfl
  apply diagonal_transvection_induction_of_det_ne_zero P g.val hg
  · exact fun d _ => h d
  · intro t u hu
    have hdet : GeneralLinearGroup.det u = 1 := by
      apply Units.ext
      rw [GeneralLinearGroup.val_det_apply, hu, t.det]
      rfl
    rw [transvection_char χ t u hu, hdet, map_one]
  · intro A B hA hB h₁ h₂ u hu
    let a := GeneralLinearGroup.mkOfDetNeZero A hA
    let b := GeneralLinearGroup.mkOfDetNeZero B hB
    have hab : u = a * b := Units.ext hu
    rw [hab, map_mul, map_mul, map_mul, h₁ a rfl, h₂ b rfl]

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- A nonarchimedean local field has a second-countable topology. -/
theorem second_countable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : SecondCountableTopology K := by
  let := IsTopologicalAddGroup.rightUniformSpace K
  have := isUniformAddGroup_of_addCommGroup (G := K)
  let _ : (Valued.v (R := K)).RankOne :=
    { hom' := IsRankLeOne.nonempty.some.emb (R := K).comp MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  open scoped Valued in
    have : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
    infer_instance

/-- Haar scaling of the coordinate action, defined using Mathlib's character. -/
def modulus : GL ι K →* ℝ≥0 :=
  have : ContinuousConstSMul ((ι → K) ≃ₗ[K] (ι → K)) (ι → K) :=
    ⟨fun e => IsModuleTopology.continuous_of_linearMap e.toLinearMap⟩
  (distribHaarChar (ι → K)).comp coord.toMonoidHom

theorem modulus_mul [MeasurableSpace (ι → K)] [BorelSpace (ι → K)]
    (μ : Measure (ι → K)) [μ.IsAddHaarMeasure] [μ.Regular] (g : GL ι K)
    (S : Set (ι → K)) :
    (modulus g : ℝ≥0∞) * μ S = μ (coord g '' S) := by
  have : ContinuousConstSMul ((ι → K) ≃ₗ[K] (ι → K)) (ι → K) :=
    ⟨fun e => IsModuleTopology.continuous_of_linearMap e.toLinearMap⟩
  exact distribHaarChar_mul μ (coord g) S

theorem modulus_diagonal (d : ι → K) (g : GL ι K) (hg : g.val = diagonal d) :
    modulus g = distribHaarChar K (GeneralLinearGroup.det g) := by
  let := borel K
  have : BorelSpace K := ⟨rfl⟩
  have := second_countable K
  let μ := addHaar (G := K)
  let ν := Measure.pi fun _ : ι => μ
  let S := Set.univ.pi fun _ : ι => (𝒪[K] : Set K)
  have ho : IsOpen S := isOpen_set_pi (Set.finite_univ)
    fun _ _ => (valuation K).isOpen_valuationSubring
  have hc : IsCompact S := isCompact_univ_pi
    fun _ => IsNonarchimedeanLocalField.isCompact_closedBall K 1
  have hn : S.Nonempty := ⟨0, fun _ _ => zero_mem _⟩
  have hdet : (GeneralLinearGroup.det g : K) = ∏ i, d i := by
    rw [GeneralLinearGroup.val_det_apply, hg, det_diagonal]
  have hd : ∏ i, d i ≠ 0 := hdet ▸ (GeneralLinearGroup.det g).ne_zero
  let u (i : ι) := Units.mk0 (d i) (Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ _))
  have he : GeneralLinearGroup.det g = ∏ i, u i := by
    apply Units.ext
    rw [Units.coe_prod, hdet]
    rfl
  have hi : coord g '' S = Set.univ.pi fun i => u i • (𝒪[K] : Set K) := by
    have hp : ⇑(coord g) = Pi.map fun i v => u i • v := by
      funext v i
      rw [coord_apply, hg, mulVec_diagonal]
      rfl
    rw [hp, Set.piMap_image_univ_pi]
    rfl
  apply ENNReal.coe_injective
  apply (ENNReal.mul_left_inj (ho.measure_pos ν hn).ne' hc.measure_ne_top).mp
  rw [modulus_mul, hi, he, map_prod]
  change _ = ENNReal.ofNNRealHom (∏ i, distribHaarChar K (u i)) * _
  rw [map_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (distribHaarChar_mul μ (u i) (𝒪[K] : Set K)).symm

theorem modulus_det (g : GL ι K) :
    modulus g = distribHaarChar K (GeneralLinearGroup.det g) :=
  char_det_of_diagonal _ _ modulus_diagonal g

omit [DecidableEq ι] in
/-- The linear change of variables formula on a finite power, for arbitrary
subsets and any regular additive Haar measure. -/
theorem haar_pi [MeasurableSpace (ι → K)] [BorelSpace (ι → K)]
    (μ : Measure (ι → K)) [μ.IsAddHaarMeasure] [μ.Regular]
    (L : (ι → K) ≃ₗ[K] (ι → K)) (S : Set (ι → K)) :
    μ (L '' S) = (distribHaarChar K L.det : ℝ≥0∞) * μ S := by
  classical
  obtain ⟨g, rfl⟩ := coord.surjective L
  have h : (coord g).det = GeneralLinearGroup.det g := by
    apply Units.ext
    rw [LinearEquiv.coe_det, GeneralLinearGroup.val_det_apply]
    exact LinearMap.det_toLin' g.val
  rw [h, ← modulus_det, modulus_mul]

omit [DecidableEq ι] in
/-- Transfer the determinant formula along a linear coordinate chart. -/
theorem haar_chart {V : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (e : V ≃ₗ[K] (ι → K))
    (he : Continuous e) (he' : Continuous e.symm)
    (L : V ≃ₗ[K] V) (S : Set V) :
    μ (L '' S) = (distribHaarChar K L.det : ℝ≥0∞) * μ S := by
  let := borel (ι → K)
  have : BorelSpace (ι → K) := ⟨rfl⟩
  have := second_countable K
  have : IsAddHaarMeasure (μ.map e) := e.toAddEquiv.isAddHaarMeasure_map μ he he'
  let c := (Homeomorph.mk e.toEquiv he he').toMeasurableEquiv
  have hmap (T : Set V) : μ.map e (e '' T) = μ T := by
    rw [show μ.map e (e '' T) = μ (e ⁻¹' e '' T) from c.map_apply _,
      e.injective.preimage_image]
  have h := haar_pi (μ.map e) ((e.symm.trans L).trans e) (e '' S)
  have hi : (e.symm.trans L |>.trans e) '' (e '' S) = e '' (L '' S) := by
    rw [Set.image_image, Set.image_image]
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [hi, hmap, hmap, LinearEquiv.det_conj] at h
  exact h

variable {a b : Type*} [Fintype a] [Fintype b]

/-- Haar measure on the space of rectangular matrices. -/
theorem haar_matrix [MeasurableSpace (Matrix a b K)] [BorelSpace (Matrix a b K)]
    (μ : Measure (Matrix a b K)) [μ.IsAddHaarMeasure]
    (L : Matrix a b K ≃ₗ[K] Matrix a b K) (S : Set (Matrix a b K)) :
    μ (L '' S) = (distribHaarChar K L.det : ℝ≥0∞) * μ S := by
  let e := (rowLinearEquiv a b K K).trans (LinearEquiv.curry K K a b).symm
  have he : Continuous e := continuous_pi fun p => continuous_id.matrix_elem p.1 p.2
  have he' : Continuous e.symm := continuous_matrix fun i j => continuous_apply (i, j)
  exact haar_chart μ e he he' L S

open BlockUnipotent

variable [DecidableEq a] [DecidableEq b]

/-- Scaling of the unipotent coordinates under conjugation by a Levi pair. -/
theorem haar_action [MeasurableSpace (Matrix a b K)] [BorelSpace (Matrix a b K)]
    (μ : Measure (Matrix a b K)) [μ.IsAddHaarMeasure]
    (A : GL a K) (B : GL b K) (S : Set (Matrix a b K)) :
    μ ((fun X => A.val * X * (B⁻¹).val) '' S) =
      ((distribHaarChar K (GeneralLinearGroup.det A) ^ Fintype.card b *
        (distribHaarChar K (GeneralLinearGroup.det B))⁻¹ ^ Fintype.card a : ℝ≥0) : ℝ≥0∞) *
      μ S := by
  change μ (action A B '' S) = _
  rw [haar_matrix, det_action, map_mul, map_pow, map_pow, map_inv]

/-- Haar scaling expressed inside the ambient group via the injective
radical coordinates, including the two sides of the conjugation. -/
theorem haar_conjugation [MeasurableSpace (Matrix a b K)] [BorelSpace (Matrix a b K)]
    (μ : Measure (Matrix a b K)) [μ.IsAddHaarMeasure]
    (A : GL a K) (B : GL b K) (S : Set (Matrix a b K)) :
    μ (n ⁻¹' ((fun g => diag A B * g * (diag A B)⁻¹) '' (n '' S))) =
      ((distribHaarChar K (GeneralLinearGroup.det A) ^ Fintype.card b *
        (distribHaarChar K (GeneralLinearGroup.det B))⁻¹ ^ Fintype.card a : ℝ≥0) : ℝ≥0∞) *
      μ S := by
  rw [Set.image_image]
  simp_rw [conjugate]
  rw [← Set.image_image, n_injective.preimage_image, haar_action]

/-- The same factor in the residue-cardinality normalization. -/
theorem haar_action_normalized [MeasurableSpace (Matrix a b K)] [BorelSpace (Matrix a b K)]
    (μ : Measure (Matrix a b K)) [μ.IsAddHaarMeasure]
    (A : GL a K) (B : GL b K) (S : Set (Matrix a b K)) :
    μ ((fun X => A.val * X * (B⁻¹).val) '' S) =
      ((((Nat.card 𝓀[K] : ℝ≥0) ^
        (valueGroupWithZeroIsoInt K (valuation K A.val.det)).log) ^ Fintype.card b *
        ((Nat.card 𝓀[K] : ℝ≥0) ^
          (valueGroupWithZeroIsoInt K (valuation K B.val.det)).log)⁻¹ ^ Fintype.card a :
        ℝ≥0) : ℝ≥0∞) * μ S := by
  rw [haar_action, BlockLocal.haar_val, BlockLocal.haar_val, GeneralLinearGroup.val_det_apply,
    GeneralLinearGroup.val_det_apply]

/-- The diagonal pair `(π,1)` shrinks the one-dimensional root group by `1/q`. -/
theorem diag_uniformizer [MeasurableSpace (Matrix (Fin 1) (Fin 1) K)]
    [BorelSpace (Matrix (Fin 1) (Fin 1) K)]
    (μ : Measure (Matrix (Fin 1) (Fin 1) K)) [μ.IsAddHaarMeasure]
    (π : Kˣ) (hπ : valueGroupWithZeroIsoInt K (valuation K π) = WithZero.exp (-1 : ℤ))
    (S : Set (Matrix (Fin 1) (Fin 1) K)) :
    μ (action (GeneralLinearGroup.scalar (Fin 1) π) 1 '' S) =
      (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ * μ S := by
  rw [haar_matrix, det_action, GeneralLinearGroup.det_scalar]
  have hq : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp [BlockLocal.haar_uniformizer π hπ, ENNReal.coe_inv hq]

/-- The compact open lattice of integral matrices in the radical coordinates. -/
def integerLattice (a b K : Type*) [Fintype a] [Fintype b]
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    TopologicalSpace.PositiveCompacts (Matrix a b K) := by
  let S := Set.univ.pi fun _ : a => Set.univ.pi fun _ : b => (𝒪[K] : Set K)
  have hc : IsCompact S := isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => IsNonarchimedeanLocalField.isCompact_closedBall K 1
  have ho : IsOpen S := isOpen_set_pi Set.finite_univ fun _ _ =>
    isOpen_set_pi Set.finite_univ fun _ _ => (valuation K).isOpen_valuationSubring
  exact ⟨⟨S, hc⟩, show (interior S).Nonempty from
    ho.interior_eq.symm ▸ (show S.Nonempty from ⟨0, fun _ _ _ _ => zero_mem _⟩)⟩

/-- With the integral lattice normalized to have volume one, the image of
that lattice under the root action of `diag(π,1)` has volume exactly `1/q`. -/
theorem uniformizer_lattice [MeasurableSpace (Matrix (Fin 1) (Fin 1) K)]
    [BorelSpace (Matrix (Fin 1) (Fin 1) K)]
    (π : Kˣ) (hπ : valueGroupWithZeroIsoInt K (valuation K π) = WithZero.exp (-1 : ℤ)) :
    let L := integerLattice (Fin 1) (Fin 1) K
    addHaarMeasure L (action (GeneralLinearGroup.scalar (Fin 1) π) 1 '' (L : Set _)) =
      (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ := by
  intro L
  rw [diag_uniformizer _ π hπ, addHaarMeasure_self, mul_one]

end LFInfra.RepAuto.BlockHaar
