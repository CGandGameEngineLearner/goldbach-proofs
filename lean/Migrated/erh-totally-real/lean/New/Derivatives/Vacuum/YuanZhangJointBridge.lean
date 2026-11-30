import Lib.CM.Colmez.FaltingsHeightChart
import New.Derivatives.Vacuum.JointStageRealization
import New.Derivatives.Vacuum.YuanZhangScaledBridge

/-!
# Frozen M1 `ERH.JointStageRealization` Height & Linear-Part Bridge (`EF-PLAN-002 C-HEIGHT-BRIDGE`)

Restates the Lane Heights `hμ_det` bridge directly on `carbon-24`'s frozen M1 realization
`J : ERH.JointStageRealization P s` (`JointStageRealization.lean`) and proves the **exact
unconditional identity** linking the canonical `ScaledReciprocity` scale table directly to the
Jacobian determinant `J.linearPartX` of `J.model.X` (via the fixed integral étale origin chart
`J.originCoords`, whose Lie lattice is `stdLattice` identically and hence has
`coordinateLatticeDegree = 0`!):
```
∑ τ : P.Φ s, avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ‖ ^ 2))
  = 2 * [P.E s : P.F] * (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType
    + (2 / [J.model.K : ℚ]) * Real.log |Nm_{J.model.K / ℚ} (det J.linearPartX)|
```
ZERO `h_eig`, ZERO `CubeLaw`, ZERO `M_bot`, ZERO existential chart `w`, ZERO existential `R.matrix`!
-/

noncomputable section

namespace ERH.JointStageRealization

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Module Matrix
  New New.Arakelov New.Variety New.Space ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private def mulDiagGL {T : Type} [Field T] {I : Type} [Fintype I] [DecidableEq I]
    (M : GL I T) (β : I → T) (hβ : ∀ i, β i ≠ 0) : GL I T where
  val := M.val * Matrix.diagonal β
  inv := Matrix.diagonal (fun i ↦ (β i)⁻¹) * M.inv
  val_inv := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal β), Matrix.diagonal_mul_diagonal]
    have hd : Matrix.diagonal (fun i ↦ β i * (β i)⁻¹) = (1 : Matrix I I T) := by
      ext i j
      by_cases h : i = j
      · subst h; simp [mul_inv_cancel₀ (hβ i)]
      · simp [h]
    rw [hd, Matrix.one_mul, M.val_inv]
  inv_val := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M.inv, M.inv_val, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [inv_mul_cancel₀ (hβ i)]
    · simp [h]

private theorem signedCharts_point_zero {L F : Type} [Field L] [Field F] [CMType F] [WeilData F]
    {σ : L →+* ℂ} {N : CubicalFibreModel (Spec (of (𝓞 L)))}
    (C : SignedCharts σ N F) :
    C.point 0 = CubicalFibreModel.complexBase σ ≫ N.origin := by
  let π : Over.mk (CubicalFibreModel.complexBase σ) ⟶ Over.mk (𝟙 _) :=
    Over.homMk (CubicalFibreModel.complexBase σ)
  have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ N.group) = 0 := by simp
  change (C.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ N.group)).left
  rw [map_zero, h]

/-- Invertible Jacobian matrix `M_X ∈ GL (P.Φ s) J.model.K` of the algebraic coordinate series
`J.model.X` (`M_X τ τ' = coeff (Finsupp.single τ' 1) (J.model.X τ)`), invertible directly from
`J.model.hX_lin`. -/
def linearPartX {P : New.Parameters k} {s : ℕ} (J : JointStageRealization P s) :
    GL (P.Φ s) J.model.K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1) (J.model.X τ))
    (isUnit_iff_ne_zero.1 J.model.hX_lin)

@[simp]
lemma linearPartX_apply {P : New.Parameters k} {s : ℕ} (J : JointStageRealization P s)
    (τ τ' : P.Φ s) :
    J.linearPartX.val τ τ' = MvPowerSeries.coeff (Finsupp.single τ' 1) (J.model.X τ) := rfl

/-- The canonical `ScaledReciprocity` on `J.modelStage` directly from `J : JointStageRealization P s`. -/
def canonicalScaledReciprocity {P : New.Parameters k} {s : ℕ} (J : JointStageRealization P s) :
    J.modelStage.ScaledReciprocity (TM := J.model)
      (ERH.ConjugateHostEndpoint.canonicalChartCoords J.modelStage J.modelStage_powers) :=
  ERH.ConjugateHostEndpoint.canonicalScaledReciprocity
    (TM := J.model) J.modelStage J.modelStage_powers J.hvac_modelStage

/-- The canonical marked axis lattice on `J.modelStage` directly from `J : JointStageRealization P s`. -/
def canonicalMarkedAxisLattice {P : New.Parameters k} {s : ℕ} (J : JointStageRealization P s) :
    letI : NumberField J.canonicalScaledReciprocity.field := J.canonicalScaledReciprocity.numberField
    Submodule (𝓞 J.canonicalScaledReciprocity.field) (P.Φ s → J.canonicalScaledReciprocity.field) :=
  ERH.ConjugateHostEndpoint.canonicalMarkedAxisLattice
    (TM := J.model) J.modelStage J.modelStage_powers J.hvac_modelStage

private theorem isEtaleChart_comp_equiv {S X : Scheme} {f : X ⟶ S} {ι ι' : Type}
    {V : X.Opens} {z : ι → Γ(X, V)} (hz : IsEtaleChart f V z) (e : ι' ≃ ι) :
    IsEtaleChart f V (z ∘ e) := by
  intro C D ψ _ t x l hV hx hl
  have hl' : ψ ∘ (l ∘ e.symm) = (fun s ↦ PointFn.ofSection s D x) ∘ z := by
    funext i
    have h := congrFun hl (e.symm i)
    simpa [Function.comp_def] using h
  obtain ⟨y, ⟨hy1, hy2⟩, huniq⟩ := hz x (l ∘ e.symm) hV hx hl'
  refine ⟨y, ⟨hy1, by funext i'; simpa [Function.comp_def] using congrFun hy2 (e i')⟩,
    fun y' ⟨hy'1, hy'2⟩ ↦ ?_⟩
  refine huniq y' ⟨hy'1, ?_⟩
  funext i
  have h := congrFun hy'2 (e.symm i)
  simpa [Function.comp_def] using h

private theorem exists_isLieChart_of_isEtaleChart_zero
    {K : Type} [Field K] [NumberField K] {O : Type} [Ring O]
    {A : Over (Spec (of (𝓞 K)))} [AddObj A] [ModuleObj O A]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    (hz : IsEtaleChart A.hom V z)
    (h_zero : LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 K)))) ⟶ A).left V) :
    ∃ m : O → Matrix ι ι (of K), IsLieChart A (genericBase K) V z m := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hz' : IsEtaleChart A.hom V (z ∘ e) := isEtaleChart_comp_equiv hz e
  obtain ⟨m₀, hm₀⟩ := hz'.exists_isLieChart_on_base (O := O) (𝟙 (Spec (of (𝓞 K)))) h_zero
  have hlie' : IsLieChart A (genericBase K) V (z ∘ e)
      (fun a : O ↦ (m₀ a).map (ofHom (algebraMap (𝓞 K) K))) :=
    hm₀ (t := genericBase K) (φ := ofHom (algebraMap (𝓞 K) K)) (Category.comp_id _)
  refine ⟨fun a ↦ Matrix.of fun i j ↦ (m₀ a (e.symm i) (e.symm j) : K), hz, fun C φ t ht ↦ ?_⟩
  refine ⟨(hlie'.2 ht).1, fun D ψ _ y hy ↦ ⟨fun a ↦ ?_, fun x hx ↦ ?_⟩⟩
  · have h1 := ((hlie'.2 ht).2 hy).1 a
    funext i
    have h2 := congrFun h1 (e.symm i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h2 ⊢
    change tangentCoords z (a • y) i =
      ∑ j : ι, φ (algebraMap (𝓞 K) K (m₀ a (e.symm i) (e.symm j))) * tangentCoords z y j
    have hsum : (∑ k : Fin (Fintype.card ι),
        φ ((m₀ a).map (ofHom (algebraMap (𝓞 K) K)) (e.symm i) k) *
          tangentCoords (z ∘ e) y k) =
        ∑ j : ι, φ (algebraMap (𝓞 K) K (m₀ a (e.symm i) (e.symm j))) * tangentCoords z y j := by
      refine Fintype.sum_equiv e _ _ fun k ↦ ?_
      simp [tangentCoords]
    rw [← hsum]
    simpa [tangentCoords] using h2
  · have h1 := ((hlie'.2 ht).2 hy).2 x hx
    funext i
    simpa [tangentCoords] using congrFun h1 (e.symm i)

/-- **Unconditional exact Lie lattice of any integral étale origin chart (`stdLattice`):**
if `(V, z)` is an étale chart on `A / Spec (𝓞 K)` whose open `V` contains the entire integral
zero section `0 : Spec (𝓞 K) ⟶ A`, then `lieLattice A z = stdLattice K ι` identically! -/
theorem lieLattice_eq_stdLattice_of_isEtaleChart_zero
    {K : Type} [Field K] [NumberField K]
    {A : Over (Spec (of (𝓞 K)))} [AddObj A]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    (hz : IsEtaleChart A.hom V z)
    (h_zero : LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 K)))) ⟶ A).left V) :
    lieLattice A z = Submodule.span (𝓞 K) (Set.range fun i : ι ↦ (Pi.single i 1 : ι → K)) := by
  have h0_in : LandsIn (0 : Over.mk (intDualBase K) ⟶ A).left V := by
    have h0eq : (0 : Over.mk (intDualBase K) ⟶ A).left =
        intDualBase K ≫ (0 : Over.mk (𝟙 (Spec (of (𝓞 K)))) ⟶ A).left := by
      have h : (Over.homMk (intDualBase K) :
          Over.mk (intDualBase K) ⟶ Over.mk (𝟙 (Spec (of (𝓞 K))))) ≫
          (0 : Over.mk (𝟙 (Spec (of (𝓞 K)))) ⟶ A) = 0 := New.comp_zero _
      exact (congrArg CommaMorphism.left h).symm
    rw [h0eq]
    exact h_zero.comp (intDualBase K)
  have h0_gen : (0 : Over.mk (genDualBase K) ⟶ A).left =
      Spec.map (ofHom (dualIncl K)) ≫ (0 : Over.mk (intDualBase K) ⟶ A).left := by
    have h : (Over.homMk (Spec.map (ofHom (dualIncl K))) :
        Over.mk (genDualBase K) ⟶ Over.mk (intDualBase K)) ≫
        (0 : Over.mk (intDualBase K) ⟶ A) = 0 := New.comp_zero _
    exact (congrArg CommaMorphism.left h).symm
  have hred : Spec.map (ofHom (TrivSqZeroExt.fstHom (𝓞 K) (𝓞 K) (𝓞 K)).toRingHom) ≫
      intDualBase K = 𝟙 (Spec (of (𝓞 K))) := by
    rw [intDualBase, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ by simp))).trans
      (Spec.map_id _)
  have hy_in_of (y : Over.mk (intDualBase K) ⟶ A) (hy : IsIntegralTangent A y) :
      LandsIn y.left V := by
    refine (New.isSqZeroExt_fstHom (R := 𝓞 K) (M := 𝓞 K)).landsIn_of_comp ?_
    have h1 := congrArg CommaMorphism.left hy
    change Spec.map (ofHom (TrivSqZeroExt.fstHom (𝓞 K) (𝓞 K) (𝓞 K)).toRingHom) ≫ y.left =
      (Spec.map (ofHom (TrivSqZeroExt.fstHom (𝓞 K) (𝓞 K) (𝓞 K)).toRingHom) ≫ intDualBase K) ≫
        (0 : Over.mk (𝟙 (Spec (of (𝓞 K)))) ⟶ A).left at h1
    rw [hred, Category.id_comp] at h1
    rwa [h1]
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy_in := hy_in_of y hy
    have hval (i : ι) :
        lieCoords A z y i = algebraMap (𝓞 K) K (tangentCoords z y i).snd := by
      simp only [lieCoords, tangentCoords, genericTangent, Over.comp_left, Over.homMk_left]
      have h0g : (0 : Over.mk (genDualBase K) ⟶ A).left =
          Spec.map (ofHom (dualIncl K)) ≫ (0 : Over.mk (intDualBase K) ⟶ A).left := h0_gen
      rw [PointFn.isRegularOn_ofSection (z i) _ _ hy_in]
      change (dualIncl K (PointFn.ofSection (z i) _ y.left) -
        PointFn.ofSection (z i) _ (0 : Over.mk (genDualBase K) ⟶ A).left).snd = _
      rw [h0g, PointFn.isRegularOn_ofSection (z i) _ _ h0_in]
      change (dualIncl K (PointFn.ofSection (z i) _ y.left) -
        dualIncl K (PointFn.ofSection (z i) _ (0 : Over.mk (intDualBase K) ⟶ A).left)).snd = _
      rw [← map_sub]
      simp [dualIncl, Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl]
    have hsum : lieCoords A z y =
        ∑ i : ι, (tangentCoords z y i).snd • (Pi.single i (1 : K) : ι → K) := by
      funext j
      rw [hval j, Finset.sum_apply]
      simp [Algebra.smul_def, Pi.single_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    let l : ι → TrivSqZeroExt (𝓞 K) (𝓞 K) :=
      fun j ↦ TrivSqZeroExt.inr ((Pi.single i (1 : 𝓞 K) : ι → 𝓞 K) j)
    have hl_zero : ∀ j : ι,
        (ofHom (TrivSqZeroExt.fstHom (𝓞 K) (𝓞 K) (𝓞 K)).toRingHom) (l j) = 0 := fun j ↦ by
      simp [l]
    obtain ⟨y, ⟨hy, hcoords⟩, -⟩ :=
      hz.existsUnique_tangentCoords_eq (A := A) (t := intDualBase K)
        (ψ := ofHom (TrivSqZeroExt.fstHom (𝓞 K) (𝓞 K) (𝓞 K)).toRingHom)
        h0_in New.isSqZeroExt_fstHom l hl_zero
    have hy_in := hy_in_of y hy
    refine Submodule.subset_span ⟨y, hy, ?_⟩
    funext j
    simp only [lieCoords, tangentCoords, genericTangent, Over.comp_left, Over.homMk_left]
    rw [PointFn.isRegularOn_ofSection (z j) _ _ hy_in]
    change (dualIncl K (PointFn.ofSection (z j) _ y.left) -
      PointFn.ofSection (z j) _ (0 : Over.mk (genDualBase K) ⟶ A).left).snd = _
    rw [h0_gen, PointFn.isRegularOn_ofSection (z j) _ _ h0_in]
    change (dualIncl K (PointFn.ofSection (z j) _ y.left) -
      dualIncl K (PointFn.ofSection (z j) _ (0 : Over.mk (intDualBase K) ⟶ A).left)).snd = _
    rw [← map_sub]
    have hj := congrFun hcoords j
    change (dualIncl K (tangentCoords z y j)).snd = (Pi.single i (1 : K) : ι → K) j
    rw [hj]
    by_cases h : j = i
    · subst h; simp [l, dualIncl]
    · simp [l, dualIncl, h]

/-- Unconditional Lie-lattice identity for the fixed étale origin chart `J.originCoords` on
`J.chartStage`: `lieLattice J.chartStage.principal.group J.originCoords = stdLattice`. -/
theorem lieLattice_originCoords_eq_stdLattice {P : New.Parameters k} {s : ℕ}
    (J : JointStageRealization P s) :
    lieLattice J.chartStage.principal.group J.originCoords =
      Submodule.span (𝓞 J.chartField)
        (Set.range fun τ : P.Φ s ↦ (Pi.single τ 1 : P.Φ s → J.chartField)) :=
  lieLattice_eq_stdLattice_of_isEtaleChart_zero J.originCoords_isEtale J.origin_landsIn

private theorem coordinateDeriv_originCoords_eq_linearPartX {P : New.Parameters k} {s : ℕ}
    (J : JointStageRealization P s) (v : P.Φ s → ℂ) :
    J.chartStage.chart.coordinateDeriv J.originCoords (fun p ↦ J.model.s_upper p.1 * v p.1) =
      (J.linearPartX.val.map J.model.K.val) *ᵥ v := by
  let G := J.chartStage
  have h0_in : LandsIn (G.chart.point 0) J.originOpen := by
    rw [signedCharts_point_zero G.chart]
    exact J.origin_landsIn.comp _
  have hcol (τ : P.Φ s) :
      G.chart.coordinateDeriv J.originCoords
          (fun p ↦ J.model.s_upper p.1 * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) p.1) =
        fun j ↦ (J.linearPartX.val.map J.model.K.val) j τ := by
    funext j
    have hX := congrArg (MvPowerSeries.coeff (Finsupp.single () 1))
      (J.X_reads j (Pi.single τ (1 : ℂ)))
    have hlhs : MvPowerSeries.coeff (Finsupp.single () 1)
        (MvPowerSeries.rename (fun _ : P.Φ s ↦ ())
          (MvPowerSeries.rescale (Pi.single τ (1 : ℂ))
            ((J.model.X j).map J.model.K.val.toRingHom))) =
        (J.linearPartX.val.map J.model.K.val) j τ := by
      rw [MvPowerSeries.coeff_rename]
      rw [Finset.sum_eq_single (Finsupp.single τ 1)]
      · simp [MvPowerSeries.coeff_rescale, linearPartX]
      · intro d hd hne
        have hmap : Finsupp.mapDomain (fun _ : P.Φ s ↦ ()) d = Finsupp.single () 1 :=
          (Set.Finite.mem_toFinset _).1 hd
        have hdeg1 : d.degree = 1 := by
          have h1 : (Finsupp.mapDomain (fun _ : P.Φ s ↦ ()) d).sum (fun _ n ↦ n) =
              d.sum (fun _ n ↦ n) :=
            Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
          rw [hmap, Finsupp.sum_single_index rfl] at h1
          have h2 : d.sum (fun _ n ↦ n) = ∑ x : P.Φ s, d x :=
            Finsupp.sum_fintype d _ fun _ ↦ rfl
          rw [Finsupp.degree_eq_sum, ← h2]
          exact h1.symm
        obtain ⟨t, ht⟩ : ∃ t : P.Φ s, d t ≠ 0 := by
          by_contra hall; push Not at hall
          have h0' : d = 0 := by ext a; exact hall a
          rw [h0', map_zero] at hdeg1; omega
        have ht_ne : t ≠ τ := by
          intro hEq; subst hEq; apply hne
          ext a
          by_cases ha : a = t
          · subst ha; have hle := Finsupp.le_degree a d; simp; omega
          · have hsum : d t + d a ≤ d.degree := by
              rw [Finsupp.degree_eq_sum]
              calc d t + d a = ∑ x ∈ ({t, a} : Finset (P.Φ s)), d x := by
                    rw [Finset.sum_pair (Ne.symm ha)]
                _ ≤ ∑ x : P.Φ s, d x := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
            simp [ha]; omega
        rw [MvPowerSeries.coeff_rescale, Finsupp.prod,
          Finset.prod_eq_zero (Finsupp.mem_support_iff.2 ht)
            (by rw [Pi.single_eq_of_ne ht_ne, zero_pow ht]), zero_mul]
      · intro hnot; exfalso; apply hnot
        rw [Set.Finite.mem_toFinset]
        simp [Finsupp.mapDomain_single]
    let w : P.Φ s × Unit → ℂ := fun p ↦ J.model.s_upper p.1 * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) p.1
    let f : (P.Φ s × Unit → ℂ) → ℂ := fun x ↦ PointFn.ofSection (J.originCoords j) (of ℂ) (G.chart.point x)
    have hpt_arg (c : ℂ) :
        (fun y : P.Φ s × Unit ↦ J.model.s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)) =
          c • w := by
      funext y; simp only [w, Pi.smul_apply, smul_eq_mul]; ring
    have hX' : (J.linearPartX.val.map J.model.K.val) j τ =
        PowerSeries.coeff 1 (New.taylorAtZero fun c : ℂ ↦ f (c • w) - f 0) := by
      rw [← hlhs]
      change MvPowerSeries.coeff (Finsupp.single () 1) _ =
        MvPowerSeries.coeff (Finsupp.single () 1) (New.taylorAtZero fun c : ℂ ↦ f (c • w) - f 0)
      simpa only [f, G, JointStageRealization.chartStage, hpt_arg] using hX
    rw [New.coeff_taylorAtZero] at hX'
    have hana : AnalyticAt ℂ f 0 :=
      ((G.chart.holomorphic 0) (PointFn.isRegularOn_ofSection (J.originCoords j)) h0_in).2
    have hder : HasDerivAt (fun c : ℂ ↦ f (c • w)) (fderiv ℂ f 0 w) 0 := by
      have hf' : HasFDerivAt f (fderiv ℂ f 0) ((ContinuousLinearMap.toSpanSingleton ℂ w) 0) := by
        simpa using hana.differentiableAt.hasFDerivAt
      simpa [Function.comp_def] using
        hf'.comp_hasDerivAt (x := 0) (ContinuousLinearMap.toSpanSingleton ℂ w).hasDerivAt
    have hderiv_eq : deriv (fun c : ℂ ↦ f (c • w) - f 0) 0 = fderiv ℂ f 0 w := by
      rw [deriv_sub_const]; exact hder.deriv
    change fderiv ℂ f 0 w = (J.linearPartX.val.map J.model.K.val) j τ
    rw [← hderiv_eq]
    simpa [iteratedDeriv_one] using hX'.symm
  have hv_sum : (fun p : P.Φ s × Unit ↦ J.model.s_upper p.1 * v p.1) =
      ∑ τ : P.Φ s, v τ • (fun p : P.Φ s × Unit ↦
        J.model.s_upper p.1 * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) p.1) := by
    funext p
    rw [Finset.sum_apply]
    simp [Pi.single_apply, mul_comm]
  rw [hv_sum, map_sum]
  funext j
  rw [Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [show J.chartStage.chart.coordinateDeriv J.originCoords
      (fun p ↦ J.model.s_upper p.1 * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) p.1) j =
      (J.linearPartX.val.map J.model.K.val) j τ from congrFun (hcol τ) j, mul_comm]

private theorem exists_groupBaseChange_between_over
    {P : New.Parameters k} {s : ℕ}
    {K₀ K_c K_m : IntermediateField ℚ ℂ} [NumberField K₀] [NumberField K_c] [NumberField K_m]
    (S₀ : MarkedPrincipalCMStage P s K₀)
    (S_c : MarkedPrincipalCMStage P s K_c) (S_m : MarkedPrincipalCMStage P s K_m)
    (h_cm : K_c ≤ K_m)
    (h_bc_c : letI := S₀.action
      (S_c.toIntegralCMStage P s).IsBaseChangeOf S₀.principal.group)
    (h_bc_m : letI := S₀.action
      (S_m.toIntegralCMStage P s).IsBaseChangeOf S₀.principal.group) :
    letI := S_m.action
    letI := S_c.action
    ∃ p : (Over.map (specMap (ringOfIntegersIncl h_cm))).obj S_m.principal.group ⟶
        S_c.principal.group,
      IsGroupBaseChange (R := 𝓞 (P.E s)) (specMap (ringOfIntegersIncl h_cm)) p := by
  let _ := S₀.action
  let _ := S_c.action
  let _ := S_m.action
  obtain ⟨j_c, p_c0, hbc_c0⟩ := h_bc_c
  obtain ⟨j_m, p_m0, hbc_m0⟩ := h_bc_m
  let p_c : (Over.map (specMap (ringOfIntegersIncl j_c))).obj S_c.principal.group ⟶
      S₀.principal.group := p_c0
  let p_m : (Over.map (specMap (ringOfIntegersIncl j_m))).obj S_m.principal.group ⟶
      S₀.principal.group := p_m0
  have hbc_c : IsGroupBaseChange (R := 𝓞 (P.E s)) (specMap (ringOfIntegersIncl j_c)) p_c := hbc_c0
  have hbc_m : IsGroupBaseChange (R := 𝓞 (P.E s)) (specMap (ringOfIntegersIncl j_m)) p_m := hbc_m0
  let b_cm := specMap (ringOfIntegersIncl h_cm)
  have hcomp_base : b_cm ≫ specMap (ringOfIntegersIncl j_c) =
      specMap (ringOfIntegersIncl j_m) := by
    change specMap (ringOfIntegersIncl h_cm) ≫ specMap (ringOfIntegersIncl j_c) = _
    rw [specMap, specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
  have hsq : p_m.left ≫ S₀.principal.group.hom =
      (S_m.principal.group.hom ≫ b_cm) ≫ specMap (ringOfIntegersIncl j_c) := by
    rw [Category.assoc, hcomp_base]; exact Over.w p_m
  let f : S_m.principal.group.left ⟶ S_c.principal.group.left :=
    hbc_c.isPullback.lift p_m.left (S_m.principal.group.hom ≫ b_cm) hsq
  let p : (Over.map b_cm).obj S_m.principal.group ⟶ S_c.principal.group :=
    Over.homMk f (hbc_c.isPullback.lift_snd _ _ _)
  have hp_comp : p.left ≫ p_c.left = p_m.left := hbc_c.isPullback.lift_fst _ _ _
  have hpb : IsPullback p.left S_m.principal.group.hom S_c.principal.group.hom b_cm :=
    IsPullback.of_right (by simpa [hp_comp, hcomp_base] using hbc_m.isPullback)
      (by simpa [p] using hbc_c.isPullback.lift_snd _ _ _) hbc_c.isPullback
  have hpush_p {U : Over (Spec (of (𝓞 K_m)))} (x : U ⟶ S_m.principal.group) :
      pushPoint p_c (show (U.hom ≫ b_cm) ≫ specMap (ringOfIntegersIncl j_c) =
        U.hom ≫ specMap (ringOfIntegersIncl j_m) by rw [Category.assoc, hcomp_base])
        ((Over.map b_cm).map x ≫ p) =
      pushPoint p_m rfl x := by
    ext; simp [pushPoint, Category.assoc, hp_comp]
  refine ⟨p, ⟨hpb, fun {U} ↦ ?_⟩⟩
  refine {
    map_add := fun x y ↦ by
      apply Over.OverMorphism.ext
      refine hbc_c.isPullback.hom_ext ?_ ?_
      · have h1 := congrArg CommaMorphism.left <|
          (hpush_p (x + y)).trans <| by
            rw [hbc_m.push_add rfl, ← hpush_p x, ← hpush_p y, ← hbc_c.push_add]
        exact h1
      · simp [Over.w]
    map_smul := fun r x ↦ by
      apply Over.OverMorphism.ext
      refine hbc_c.isPullback.hom_ext ?_ ?_
      · have h1 := congrArg CommaMorphism.left <|
          (hpush_p (r • x)).trans <| by
            rw [hbc_m.push_smul rfl, ← hpush_p x, ← hbc_c.push_smul]
        exact h1
      · simp [Over.w] }

private theorem exists_cmUnit_push_expMap {P : New.Parameters k} {s : ℕ}
    {K_c K_m : IntermediateField ℚ ℂ} [NumberField K_c] [NumberField K_m]
    (h_cm : K_c ≤ K_m)
    (S_c : MarkedPrincipalCMStage P s K_c) (S_m : MarkedPrincipalCMStage P s K_m)
    (p : (Over.map (specMap (ringOfIntegersIncl h_cm))).obj S_m.principal.group ⟶
      S_c.principal.group)
    (hbc : letI := S_m.action; letI := S_c.action
      IsGroupBaseChange (R := 𝓞 (P.E s)) (specMap (ringOfIntegersIncl h_cm)) p) :
    ∃ u : (𝓞 (P.E s))ˣ, ∀ z : P.Φ s × Unit → ℂ,
      S_m.chart.point z ≫ p.left =
        S_c.chart.point (fun q ↦ Φ q.1 ((u : 𝓞 (P.E s)) : P.E s) * z q) := by
  let _ := S_m.action
  let _ := S_c.action
  let b_cm := specMap (ringOfIntegersIncl h_cm)
  let bm := CubicalFibreModel.complexBase K_m.val.toRingHom
  let bc := CubicalFibreModel.complexBase K_c.val.toRingHom
  have hbc_eq : bm ≫ b_cm = bc := by
    change CubicalFibreModel.complexBase K_m.val.toRingHom ≫ specMap (ringOfIntegersIncl h_cm) =
      CubicalFibreModel.complexBase K_c.val.toRingHom
    rw [CubicalFibreModel.complexBase, CubicalFibreModel.complexBase, specMap,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
  let A_m := (Over.pullback bm).obj S_m.principal.group
  let A_c := (Over.pullback bc).obj S_c.principal.group
  let π_m := (Over.mapPullbackAdj bm).counit.app S_m.principal.group
  let π_c := (Over.mapPullbackAdj bc).counit.app S_c.principal.group
  have hbc_m := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) bm (A := S_m.principal.group)
  have hbc_c := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) bc (A := S_c.principal.group)
  have hpb_m : IsPullback π_m.left A_m.hom S_m.principal.group.hom bm := hbc_m.isPullback
  have hpb_c : IsPullback π_c.left A_c.hom S_c.principal.group.hom bc := hbc_c.isPullback
  have hcomp_m : (π_m.left ≫ p.left) ≫ S_c.principal.group.hom = A_m.hom ≫ bc := by
    have hwp : p.left ≫ S_c.principal.group.hom = S_m.principal.group.hom ≫ b_cm := Over.w p
    have hwπ : π_m.left ≫ S_m.principal.group.hom = A_m.hom ≫ bm := Over.w π_m
    rw [Category.assoc, hwp, ← Category.assoc, hwπ, Category.assoc, hbc_eq]
  have hcomp_pb : IsPullback (π_m.left ≫ p.left) A_m.hom S_c.principal.group.hom bc :=
    hbc_eq ▸ hpb_m.paste_horiz hbc.isPullback
  let e_left : A_m.left ⟶ A_c.left := hpb_c.lift (π_m.left ≫ p.left) A_m.hom hcomp_m
  let e_inv_left : A_c.left ⟶ A_m.left := hcomp_pb.lift π_c.left A_c.hom (Over.w π_c)
  let e : A_m ≅ A_c :=
    { hom := Over.homMk e_left (hpb_c.lift_snd _ _ _)
      inv := Over.homMk e_inv_left (hcomp_pb.lift_snd _ _ _)
      hom_inv_id := by
        apply Over.OverMorphism.ext
        refine hcomp_pb.hom_ext ?_ ?_ <;> simp [e_left, e_inv_left]
      inv_hom_id := by
        apply Over.OverMorphism.ext
        refine hpb_c.hom_ext ?_ ?_ <;> simp [e_left, e_inv_left] }
  have he_comm : e.hom.left ≫ π_c.left = π_m.left ≫ p.left := hpb_c.lift_fst _ _ _
  have hpush_comm {U : Over (Spec (of ℂ))} (z : U ⟶ A_m) :
      pushPoint p (show (U.hom ≫ bm) ≫ b_cm = U.hom ≫ bc by
        rw [Category.assoc, hbc_eq]) (pushPoint π_m rfl z) =
        pushPoint π_c rfl (z ≫ e.hom) := by
    ext; simp [pushPoint, Category.assoc, he_comm]
  have hmap_add {U : Over (Spec (of ℂ))} (x y : U ⟶ A_m) :
      (x + y) ≫ e.hom = x ≫ e.hom + y ≫ e.hom := by
    apply Over.OverMorphism.ext
    refine hpb_c.hom_ext ?_ ?_
    · have h1 := congrArg CommaMorphism.left <|
        (hpush_comm (x + y)).symm.trans <| by
          rw [hbc_m.push_add rfl, hbc.push_add, hpush_comm x, hpush_comm y, ← hbc_c.push_add rfl]
      exact h1
    · simp [Over.w]
  have hadd_e : IsAdditive e.hom :=
    New.isAdditive_of_universal (hmap_add (CartesianMonoidalCategory.fst A_m A_m)
      (CartesianMonoidalCategory.snd A_m A_m))
  have hlin_e : IsLinear (R := 𝓞 (P.E s)) e.hom := by
    refine { toIsAddMonHom := hadd_e, smul_id_comp := fun a ↦ ?_ }
    apply Over.OverMorphism.ext
    refine hpb_c.hom_ext ?_ ?_
    · have h1m : (𝟙 A_m : A_m ⟶ A_m) ≫ e.hom = e.hom := Category.id_comp e.hom
      have h1 : pushPoint π_c rfl ((a • 𝟙 A_m) ≫ e.hom) = pushPoint π_c rfl (a • e.hom) := by
        rw [← hpush_comm (a • 𝟙 A_m), hbc_m.push_smul rfl, hbc.push_smul, hpush_comm (𝟙 A_m),
          h1m, ← hbc_c.push_smul rfl]
      exact congrArg CommaMorphism.left h1
    · simp [Over.w]
  have hadd_einv : IsAdditive e.inv :=
    New.isAdditive_of_universal (by
      have h : ((CartesianMonoidalCategory.fst A_c A_c + CartesianMonoidalCategory.snd A_c A_c) ≫
            e.inv) ≫ e.hom =
          (CartesianMonoidalCategory.fst A_c A_c ≫ e.inv +
            CartesianMonoidalCategory.snd A_c A_c ≫ e.inv) ≫ e.hom := by
        rw [Category.assoc, e.inv_hom_id, Category.comp_id, hmap_add, Category.assoc,
          Category.assoc, e.inv_hom_id, Category.comp_id, Category.comp_id]
      have h' := congrArg (· ≫ e.inv) h
      simpa [Category.assoc] using h')
  let u_m := S_m.uniformisation
  let u_c := S_c.uniformisation
  obtain ⟨F, hF : ∀ w, u_c.expMap (F w) = u_m.expMap w ≫ e.hom⟩ :=
    u_c.universal ((IsAddMonHom.addMonoidHom e.hom _).comp u_m.expMap)
      ((u_m.immersive 0).1.comp_hom e.hom.left)
  obtain ⟨G, hG : ∀ w, u_m.expMap (G w) = u_c.expMap w ≫ e.inv⟩ :=
    u_m.universal ((IsAddMonHom.addMonoidHom e.inv _).comp u_c.expMap)
      ((u_c.immersive 0).1.comp_hom e.inv.left)
  have hGF : G.comp F = ContinuousLinearMap.id ℂ _ :=
    u_m.linear_ext fun w ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hG, hF, Category.assoc,
        e.hom_inv_id, Category.comp_id]
  have hFG : F.comp G = ContinuousLinearMap.id ℂ _ :=
    u_c.linear_ext fun w ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hF, hG, Category.assoc,
        e.inv_hom_id, Category.comp_id]
  have hF_comm (a : 𝓞 (P.E s)) :
      F.comp (cmActionFock (P.E s) Unit a) = (cmActionFock (P.E s) Unit a).comp F := by
    refine u_c.linear_ext fun w ↦ ?_
    have hm := S_m.cm_marked a w
    have hc := S_c.cm_marked a (F w)
    have hm' : u_m.expMap (cmActionFock (P.E s) Unit a w) = a • u_m.expMap w :=
      (hbc_m.pushAddEquiv rfl).injective (by
        change pushPoint π_m rfl (u_m.expMap (cmActionFock (P.E s) Unit a w)) =
          pushPoint π_m rfl (a • u_m.expMap w)
        rw [hbc_m.push_smul rfl]; exact hm)
    have hc' : u_c.expMap (cmActionFock (P.E s) Unit a (F w)) = a • u_c.expMap (F w) :=
      (hbc_c.pushAddEquiv rfl).injective (by
        change pushPoint π_c rfl (u_c.expMap (cmActionFock (P.E s) Unit a (F w))) =
          pushPoint π_c rfl (a • u_c.expMap (F w))
        rw [hbc_c.push_smul rfl]; exact hc)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hF, hm', hc',
      IsLinear.smul_comp, ← hF]
  have hdiag_of_comm (L : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ))
      (hL : ∀ a : 𝓞 (P.E s), L.comp (cmActionFock (P.E s) Unit a) =
        (cmActionFock (P.E s) Unit a).comp L)
      (w : P.Φ s × Unit → ℂ) (τ : P.Φ s) :
      L w (τ, ()) = L (fun _ ↦ 1) (τ, ()) * w (τ, ()) := by
    have hdiag (τ₁ τ₂ : P.Φ s) (hne : τ₁ ≠ τ₂) : L (Pi.single (τ₁, ()) 1) (τ₂, ()) = 0 := by
      have hsep : ∃ a : 𝓞 (P.E s), Φ τ₁ (a : P.E s) ≠ Φ τ₂ (a : P.E s) := by
        by_contra hall; push Not at hall
        have heq : Φ τ₁ = Φ τ₂ := RingHom.ext fun x ↦ by
          obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 (P.E s))) x
          have h1 := congrArg (Φ τ₁) hab
          have h2 := congrArg (Φ τ₂) hab
          simp only [map_mul, hall] at h1 h2
          have hb0 : Φ τ₂ ((b : 𝓞 (P.E s)) : P.E s) ≠ 0 :=
            (map_ne_zero (Φ τ₂)).2 (by exact_mod_cast nonZeroDivisors.ne_zero b.2)
          exact mul_right_cancel₀ hb0 (h1.trans h2.symm)
        exact hne (by rw [← mk_Φ τ₁, heq, mk_Φ τ₂])
      obtain ⟨a, ha⟩ := hsep
      have harg : (fun q : P.Φ s × Unit ↦ Φ q.1 (a : P.E s) * (Pi.single (τ₁, ()) (1 : ℂ) : _ → ℂ) q) =
          Φ τ₁ (a : P.E s) • (Pi.single (τ₁, ()) (1 : ℂ) : P.Φ s × Unit → ℂ) := by
        funext ⟨σ, ⟨⟩⟩; by_cases h : σ = τ₁ <;> simp [h]
      have h1 : L (cmActionFock (P.E s) Unit a (Pi.single (τ₁, ()) 1)) (τ₂, ()) =
          Φ τ₁ (a : P.E s) * L (Pi.single (τ₁, ()) 1) (τ₂, ()) := by
        change L (fun q ↦ Φ q.1 (a : P.E s) * (Pi.single (τ₁, ()) (1 : ℂ) : P.Φ s × Unit → ℂ) q) (τ₂, ()) = _
        rw [harg, map_smul]; rfl
      have hmul : Φ τ₁ (a : P.E s) * L (Pi.single (τ₁, ()) 1) (τ₂, ()) =
          Φ τ₂ (a : P.E s) * L (Pi.single (τ₁, ()) 1) (τ₂, ()) := by
        rw [← h1]
        exact congrFun (congrArg (fun M ↦ M (Pi.single (τ₁, ()) 1)) (hL a)) (τ₂, ())
      exact mul_left_cancel₀ (sub_ne_zero.2 ha) (by linear_combination hmul)
    have hw : w = ∑ σ : P.Φ s, w (σ, ()) • (Pi.single (σ, ()) (1 : ℂ) : P.Φ s × Unit → ℂ) := by
      funext ⟨σ', ⟨⟩⟩; rw [Finset.sum_apply]; simp [Pi.single_apply]
    have h1 : (fun _ : P.Φ s × Unit ↦ (1 : ℂ)) =
        ∑ σ : P.Φ s, (Pi.single (σ, ()) (1 : ℂ) : P.Φ s × Unit → ℂ) := by
      funext ⟨σ', ⟨⟩⟩; rw [Finset.sum_apply]; simp [Pi.single_apply]
    conv_lhs => rw [hw, map_sum]
    rw [Finset.sum_apply, Finset.sum_eq_single τ]
    · conv_rhs => rw [h1, map_sum]
      rw [Finset.sum_apply, Finset.sum_eq_single τ]
      · simp [mul_comm]
      · intro σ _ hne; exact hdiag σ τ hne
      · simp
    · intro σ _ hne; simp [hdiag σ τ hne]
    · simp
  have hG_comm (a : 𝓞 (P.E s)) :
      G.comp (cmActionFock (P.E s) Unit a) = (cmActionFock (P.E s) Unit a).comp G := by
    have h1 := congrArg (fun L ↦ G.comp (L.comp G)) (hF_comm a)
    simp only [ContinuousLinearMap.comp_assoc, hFG, ContinuousLinearMap.comp_id] at h1
    rw [← ContinuousLinearMap.comp_assoc G F, hGF, ContinuousLinearMap.id_comp] at h1
    exact h1.symm
  have hF_lat (w : P.Φ s × Unit → ℂ) (hw : w ∈ realLattice (P.E s) Unit) :
      F w ∈ realLattice (P.E s) Unit := by
    rw [← S_c.lattice]
    change F w ∈ u_c.lattice
    rw [u_c.eq_zero_iff, hF]
    have h0 : u_m.expMap w = 0 := (u_m.eq_zero_iff w).1 (S_m.lattice.symm ▸ hw)
    rw [h0]
    exact (IsAddMonHom.addMonoidHom e.hom _).map_zero
  have hG_lat (w : P.Φ s × Unit → ℂ) (hw : w ∈ realLattice (P.E s) Unit) :
      G w ∈ realLattice (P.E s) Unit := by
    rw [← S_m.lattice]
    change G w ∈ u_m.lattice
    rw [u_m.eq_zero_iff, hG]
    have h0 : u_c.expMap w = 0 := (u_c.eq_zero_iff w).1 (S_c.lattice.symm ▸ hw)
    rw [h0]
    exact (IsAddMonHom.addMonoidHom e.inv _).map_zero
  obtain ⟨τ₀⟩ : Nonempty (P.Φ s) := inferInstance
  -- Extract a nonzero rational element `a₀ ∈ idealLattice (P.E s) Unit` via `IsFullRankLattice`
  have hex_nz : ∃ a₀ : P.E s, (fun _ : Unit ↦ a₀) ∈ idealLattice (P.E s) Unit ∧ a₀ ≠ 0 := by
    have hne_bot : realLattice (P.E s) Unit ≠ ⊥ := by
      intro hbot
      have hspan : Submodule.span ℝ (realLattice (P.E s) Unit : Set (P.Φ s × Unit → ℂ)) = ⊤ :=
        IsZLattice.span_top
      simp [hbot] at hspan
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    obtain ⟨γ, hγ, rfl⟩ := hw
    refine ⟨γ (), hγ, fun h0 ↦ hw0 ?_⟩
    have hγ0 : γ = 0 := funext fun ⟨⟩ ↦ h0
    rw [hγ0, map_zero]
  obtain ⟨a₀, ha₀_mem, ha₀_ne⟩ := hex_nz
  have hFa₀ := hF_lat (realImageHom (fun _ : Unit ↦ a₀)) ⟨fun _ ↦ a₀, ha₀_mem, rfl⟩
  have hGa₀ := hG_lat (realImageHom (fun _ : Unit ↦ a₀)) ⟨fun _ ↦ a₀, ha₀_mem, rfl⟩
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := hFa₀
  obtain ⟨y₁, hy₁_mem, hy₁_eq⟩ := hGa₀
  let u_E : P.E s := y₀ () / a₀
  let u'_E : P.E s := y₁ () / a₀
  have hF_u (w : P.Φ s × Unit → ℂ) : F w = fun q ↦ Φ q.1 u_E * w q := by
    funext ⟨τ, ⟨⟩⟩
    have heval := congrFun hy₀_eq (τ, ())
    rw [hdiag_of_comm F hF_comm (realImageHom (fun _ ↦ a₀)) τ] at heval
    have hnz : realImageHom (fun _ : Unit ↦ a₀) (τ, ()) ≠ 0 := by
      change Φ τ a₀ / (New.WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 τ ≠ 0
      exact div_ne_zero ((map_ne_zero (Φ τ)).2 ha₀_ne) (scaleIdele_fst_ne_zero τ)
    have hF1 : F (fun _ ↦ 1) (τ, ()) = Φ τ u_E := by
      refine mul_right_cancel₀ hnz ?_
      rw [← heval]
      change Φ τ (y₀ ()) / (New.WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 τ =
        Φ τ (y₀ () / a₀) * (Φ τ a₀ / (New.WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 τ)
      rw [map_div₀, mul_div_assoc', div_mul_cancel₀ _ ((map_ne_zero (Φ τ)).2 ha₀_ne)]
    rw [hdiag_of_comm F hF_comm w τ, hF1]
  have hG_u (w : P.Φ s × Unit → ℂ) : G w = fun q ↦ Φ q.1 u'_E * w q := by
    funext ⟨τ, ⟨⟩⟩
    have heval := congrFun hy₁_eq (τ, ())
    rw [hdiag_of_comm G hG_comm (realImageHom (fun _ ↦ a₀)) τ] at heval
    have hnz : realImageHom (fun _ : Unit ↦ a₀) (τ, ()) ≠ 0 := by
      change Φ τ a₀ / (New.WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 τ ≠ 0
      exact div_ne_zero ((map_ne_zero (Φ τ)).2 ha₀_ne) (scaleIdele_fst_ne_zero τ)
    have hG1 : G (fun _ ↦ 1) (τ, ()) = Φ τ u'_E := by
      refine mul_right_cancel₀ hnz ?_
      rw [← heval]
      change Φ τ (y₁ ()) / (New.WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 τ =
        Φ τ (y₁ () / a₀) * (Φ τ a₀ / (New.WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 τ)
      rw [map_div₀, mul_div_assoc', div_mul_cancel₀ _ ((map_ne_zero (Φ τ)).2 ha₀_ne)]
    rw [hdiag_of_comm G hG_comm w τ, hG1]
  -- Both `u_E` and `u'_E` stabilize the f.g. nonzero `ℤ`-submodule `I := {a | (fun _ ↦ a) ∈ idealLattice}`, hence are integral!
  let embI : P.E s →ₗ[ℤ] (P.Φ s × Unit → ℂ) :=
    (realImageHom (E := P.E s) (n := Unit)).toIntLinearMap.comp
      (LinearMap.pi fun _ : Unit ↦ LinearMap.id)
  let I : Submodule ℤ (P.E s) := (realLattice (P.E s) Unit).comap embI
  have hI_fg : I.FG := by
    have hinj : Function.Injective (embI.domRestrict I) := fun x y hxy ↦
      Subtype.ext (congrFun (injective_realImageHom hxy) ())
    let fI : I →ₗ[ℤ] realLattice (P.E s) Unit :=
      { toFun := fun x ↦ ⟨embI x.1, x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add embI x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul embI r x.1) }
    have hfI_inj : Function.Injective fI := fun x y h ↦
      hinj (congrArg Subtype.val h)
    have : Module.Finite ℤ I := Module.Finite.of_injective fI hfI_inj
    have htop : (⊤ : Submodule ℤ I).FG := Module.Finite.fg_top
    simpa using htop.map I.subtype
  have ha₀_I : a₀ ∈ I := ⟨fun _ ↦ a₀, ha₀_mem, rfl⟩
  have hI_ne_bot : I ≠ ⊥ := fun hbot ↦ ha₀_ne ((Submodule.mem_bot ℤ).1 (hbot ▸ ha₀_I))
  have hmul_I (c : P.E s) (L : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ))
      (hL_lat : ∀ w ∈ realLattice (P.E s) Unit, L w ∈ realLattice (P.E s) Unit)
      (hL_u : ∀ w, L w = fun q ↦ Φ q.1 c * w q) (a : P.E s) (ha : a ∈ I) : c * a ∈ I := by
    have h1 : embI (c * a) = L (embI a) := by
      rw [hL_u]; funext ⟨τ, ⟨⟩⟩
      change Φ τ (c * a) / (New.WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 τ =
        Φ τ c * (Φ τ a / (New.WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 τ)
      rw [map_mul, mul_div_assoc']
    change embI (c * a) ∈ realLattice (P.E s) Unit
    rw [h1]; exact hL_lat _ ha
  have hu_int : IsIntegral ℤ u_E :=
    isIntegral_of_smul_mem_submodule I hI_ne_bot hI_fg u_E (fun a ha ↦ hmul_I u_E F hF_lat hF_u a ha)
  have hu'_int : IsIntegral ℤ u'_E :=
    isIntegral_of_smul_mem_submodule I hI_ne_bot hI_fg u'_E (fun a ha ↦ hmul_I u'_E G hG_lat hG_u a ha)
  have hmul_uE : u_E * u'_E = 1 := by
    have h := congrFun (congrArg (fun L ↦ L (fun _ ↦ 1)) hFG) (τ₀, ())
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hF_u, hG_u,
      mul_one] at h
    have h' : Φ τ₀ (u_E * u'_E) = Φ τ₀ 1 := by simpa [map_mul, map_one] using h
    exact (Φ τ₀).injective h'
  let u : (𝓞 (P.E s))ˣ :=
    ⟨⟨u_E, hu_int⟩, ⟨u'_E, hu'_int⟩, Subtype.ext hmul_uE,
      Subtype.ext (by change u'_E * u_E = 1; rw [mul_comm, hmul_uE])⟩
  refine ⟨u, fun z ↦ ?_⟩
  change ((u_m.expMap z).left ≫ π_m.left) ≫ p.left =
    (u_c.expMap (fun q ↦ Φ q.1 ((u : 𝓞 (P.E s)) : P.E s) * z q)).left ≫ π_c.left
  rw [Category.assoc, ← he_comm, ← Category.assoc, ← Over.comp_left, ← hF, hF_u]
  rfl

private theorem norm_prod_cmEmb_unit_eq_one {P : New.Parameters k} {s : ℕ}
    {F : IntermediateField ℚ ℂ} [NumberField F]
    (embE : P.Φ s → (P.E s →+* F)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (embE τ x : ℂ) = Φ τ x)
    (u : (𝓞 (P.E s))ˣ) :
    |(Algebra.norm ℚ (∏ τ : P.Φ s, embE τ ((u : 𝓞 (P.E s)) : P.E s)) : ℝ)| = 1 := by
  let x : F := ∏ τ : P.Φ s, embE τ ((u : 𝓞 (P.E s)) : P.E s)
  have hx0 : x ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ ↦
    (map_ne_zero (embE τ)).2 (by exact_mod_cast (show (u : 𝓞 (P.E s)) ≠ 0 from u.ne_zero))
  have hpt (ρ : F →ₐ[ℚ] ℂ) : ‖ρ x‖ ^ 2 = 1 := by
    have hprod_sq : ‖ρ x‖ ^ 2 =
        ∏ τ : P.Φ s, (‖ρ (embE τ ((u : 𝓞 (P.E s)) : P.E s))‖ ^ 2) := by
      simp only [x, map_prod, norm_prod, Finset.prod_pow]
    rw [hprod_sq]
    let f : P.Φ s ⊕ P.Φ s → (P.E s →ₐ[ℚ] ℂ) :=
      Sum.elim (fun τ ↦ (ρ.toRingHom.comp (embE τ)).toRatAlgHom)
        (fun τ ↦ ((starRingEnd ℂ).comp (ρ.toRingHom.comp (embE τ))).toRatAlgHom)
    have hf_bij : Function.Bijective f := by
      have hcard : Fintype.card (P.Φ s ⊕ P.Φ s) = Fintype.card (P.E s →ₐ[ℚ] ℂ) := by
        rw [Fintype.card_sum, ← Fintype.card_congr (RingHom.equivRatAlgHom (P.E s) ℂ),
          NumberField.Embeddings.card (P.E s) ℂ]
        have hfin := New.finrank_eq_two_mul_card_infinitePlace (P.E s)
        change Fintype.card (InfinitePlace (P.E s)) + Fintype.card (InfinitePlace (P.E s)) = _
        rw [hfin]; ring
      refine (Fintype.bijective_iff_injective_and_card f).2 ⟨?_, hcard⟩
      let σ : ℂ ≃+* ℂ := liftToEmbedding F.val.toRingHom ρ.toRingHom
      have hσ (y : F) : σ (y : ℂ) = ρ y :=
        RingHom.congr_fun (liftToEmbedding_comp F.val.toRingHom ρ.toRingHom) y
      have hf_eq (τ : P.Φ s) (a : P.E s) : ρ (embE τ a) = σ (Φ τ a) := by
        simpa [hemb τ a] using (hσ (embE τ a)).symm
      have h_no_cross (τ₁ τ₂ : P.Φ s) :
          (ρ.toRingHom.comp (embE τ₁)).toRatAlgHom ≠
            ((starRingEnd ℂ).comp (ρ.toRingHom.comp (embE τ₂))).toRatAlgHom := by
        intro hab
        have h1 (y : P.E s) : σ (Φ τ₁ y) = (starRingEnd ℂ) (σ (Φ τ₂ y)) := by
          have h := AlgHom.congr_fun hab y
          change ρ (embE τ₁ y) = (starRingEnd ℂ) (ρ (embE τ₂ y)) at h
          rwa [hf_eq, hf_eq] at h
        have hstar (y : P.E s) : (starRingEnd ℂ) (σ (Φ τ₂ y)) = σ ((starRingEnd ℂ) (Φ τ₂ y)) := by
          have h2 : (starRingEnd ℂ) (σ (Φ τ₂ y)) = σ (Φ τ₂ (star y)) := by
            have h := New.map_star_complex (ρ.toRingHom.comp (embE τ₂)) y
            change ρ (embE τ₂ (star y)) = (starRingEnd ℂ) (ρ (embE τ₂ y)) at h
            rw [hf_eq, hf_eq] at h
            exact h.symm
          have h3 : Φ τ₂ (star y) = (starRingEnd ℂ) (Φ τ₂ y) := New.map_star_complex (Φ τ₂) y
          rw [h2, h3]
        have h_eq_emb : Φ τ₁ = (starRingEnd ℂ).comp (Φ τ₂) :=
          RingHom.ext fun y ↦ σ.injective ((h1 y).trans (hstar y))
        have hτ : τ₁ = τ₂ := by
          have hmk1 : NumberField.InfinitePlace.mk (Φ τ₁) = τ₁ := mk_Φ τ₁
          have hmk2 : NumberField.InfinitePlace.mk ((starRingEnd ℂ).comp (Φ τ₂)) = τ₂ := by
            have hconj : NumberField.InfinitePlace.mk ((starRingEnd ℂ).comp (Φ τ₂)) =
                NumberField.InfinitePlace.mk (Φ τ₂) :=
              NumberField.InfinitePlace.mk_eq_iff.2
                (Or.inr (RingHom.ext fun x ↦ by simp [NumberField.ComplexEmbedding.conjugate]))
            rw [hconj]; exact mk_Φ τ₂
          rw [← hmk1, h_eq_emb, hmk2]
        subst hτ
        have hreal : τ₁.IsReal := by
          rw [← mk_Φ τ₁, NumberField.InfinitePlace.isReal_mk_iff]
          exact h_eq_emb.symm
        exact NumberField.InfinitePlace.not_isReal_iff_isComplex.2
          (NumberField.IsTotallyComplex.isComplex τ₁) hreal
      intro a b hab
      cases a with
      | inl τ₁ =>
        cases b with
        | inl τ₂ =>
          have h1 : ∀ y : P.E s, Φ τ₁ y = Φ τ₂ y := fun y ↦ σ.injective <| by
            have h := AlgHom.congr_fun hab y
            change ρ (embE τ₁ y) = ρ (embE τ₂ y) at h
            rwa [hf_eq, hf_eq] at h
          exact congrArg Sum.inl (by
            have heq : Φ τ₁ = Φ τ₂ := RingHom.ext h1
            rw [← mk_Φ τ₁, heq, mk_Φ τ₂])
        | inr τ₂ => exact (h_no_cross τ₁ τ₂ hab).elim
      | inr τ₁ =>
        cases b with
        | inl τ₂ => exact (h_no_cross τ₂ τ₁ hab.symm).elim
        | inr τ₂ =>
          have h1 : ∀ y : P.E s, Φ τ₁ y = Φ τ₂ y := fun y ↦ σ.injective <| (starRingEnd ℂ).injective <| by
            have h := AlgHom.congr_fun hab y
            change (starRingEnd ℂ) (ρ (embE τ₁ y)) = (starRingEnd ℂ) (ρ (embE τ₂ y)) at h
            rwa [hf_eq, hf_eq] at h
          exact congrArg Sum.inr (by
            have heq : Φ τ₁ = Φ τ₂ := RingHom.ext h1
            rw [← mk_Φ τ₁, heq, mk_Φ τ₂])
    have hnormC : (∏ τ : P.Φ s, (‖ρ (embE τ ((u : 𝓞 (P.E s)) : P.E s))‖ ^ 2 : ℂ)) =
        ((Algebra.norm ℚ ((u : 𝓞 (P.E s)) : P.E s) : ℚ) : ℂ) := by
      have hmul : (∏ τ : P.Φ s, (‖ρ (embE τ ((u : 𝓞 (P.E s)) : P.E s))‖ ^ 2 : ℂ)) =
          ∏ σ : P.E s →ₐ[ℚ] ℂ, σ ((u : 𝓞 (P.E s)) : P.E s) := by
        rw [← Fintype.prod_equiv (Equiv.ofBijective f hf_bij) _ _ fun _ ↦ rfl,
          Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun τ _ ↦ ?_
        change (‖ρ (embE τ ((u : 𝓞 (P.E s)) : P.E s))‖ ^ 2 : ℂ) =
          ρ (embE τ ((u : 𝓞 (P.E s)) : P.E s)) *
            (starRingEnd ℂ) (ρ (embE τ ((u : 𝓞 (P.E s)) : P.E s)))
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hmul, ← Algebra.norm_eq_prod_embeddings (K := ℚ) (L := P.E s) (E := ℂ)]
      rfl
    have hnorm_int : |(Algebra.norm ℚ ((u : 𝓞 (P.E s)) : P.E s) : ℝ)| = 1 := by
      have h1 : (Algebra.norm ℤ (u : 𝓞 (P.E s)) : ℚ) =
          Algebra.norm ℚ ((u : 𝓞 (P.E s)) : P.E s) :=
        Algebra.coe_norm_int (u : 𝓞 (P.E s))
      have hu_unit : IsUnit (Algebra.norm ℤ (u : 𝓞 (P.E s))) :=
        u.isUnit.map (Algebra.norm ℤ)
      rcases Int.isUnit_iff.1 hu_unit with h | h <;> simp [← h1, h]
    have hpos : (0 : ℝ) ≤ ∏ τ : P.Φ s, ‖ρ (embE τ ((u : 𝓞 (P.E s)) : P.E s))‖ ^ 2 :=
      Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
    have hreal : (∏ τ : P.Φ s, ‖ρ (embE τ ((u : 𝓞 (P.E s)) : P.E s))‖ ^ 2 : ℝ) =
        (Algebra.norm ℚ ((u : 𝓞 (P.E s)) : P.E s) : ℝ) := by
      exact_mod_cast hnormC
    rw [← abs_of_nonneg hpos, hreal, hnorm_int]
  have hlog := ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq hx0
  have hzero : avgOverComplexEmbs F (fun ρ ↦ Real.log (‖ρ x‖ ^ 2)) = 0 := by
    simp [avgOverComplexEmbs, hpt]
  rw [hzero] at hlog
  have hpos_deg : (2 / (Module.finrank ℚ F : ℝ)) ≠ 0 :=
    div_ne_zero two_ne_zero (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
  have hlog0 : Real.log |(Algebra.norm ℚ x : ℝ)| = 0 :=
    (mul_eq_zero.1 hlog.symm).resolve_left hpos_deg
  have habs_pos : 0 < |(Algebra.norm ℚ x : ℝ)| :=
    abs_pos.2 (Rat.cast_ne_zero.2 ((Algebra.norm_ne_zero_iff).2 hx0))
  exact (Real.log_eq_zero.1 hlog0).resolve_left habs_pos.ne' |>.resolve_right (by linarith)

/-- **UNCONDITIONAL M1 `ERH.JointStageRealization` Determinant-Height Identity (`EF-PLAN-002 C-HEIGHT-BRIDGE`):**
for EVERY `J : ERH.JointStageRealization P s` (ZERO `h_eig`, ZERO `CubeLaw`, ZERO `M_bot`, ZERO
existential chart `w`, ZERO existential `R.matrix`!), the sum of the complex-embedding averages of
`J.canonicalScaledReciprocity.scale` equals:
```
2 * [P.E s : P.F] * (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType
  + (2 / [J.model.K : ℚ]) * Real.log |Nm_{J.model.K / ℚ} (det J.linearPartX)|
```
where `J.linearPartX` is the invertible Jacobian matrix of `J.model.X`! -/
theorem sum_avg_canonicalScaledReciprocity_eq_log_norm_det_linearPartX
    {P : New.Parameters k} {s : ℕ} (J : JointStageRealization P s) :
    let R := J.canonicalScaledReciprocity
    letI : NumberField R.field := R.numberField
    ∑ τ : P.Φ s, avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ‖ ^ 2)) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        (2 / (Module.finrank ℚ J.model.K : ℝ)) *
          Real.log |(Algebra.norm ℚ J.linearPartX.val.det : ℝ)| := by
  let R := J.canonicalScaledReciprocity
  let _ : NumberField R.field := R.numberField
  let _ := J.modelStage.action
  let _ := J.chartStage.action
  let _ : ModuleObj (𝓞 (P.E s)) (canonicalCMStageOver P s J.chartField J.le_chartField).principal.group :=
    J.chartStage.action
  obtain ⟨p, hbc⟩ := exists_groupBaseChange_between_over
    (ERH.canonicalCMStage P s) J.chartStage J.modelStage J.chartField_le_modelK
    (ERH.canonicalCMStageOver_isBaseChangeOf P s J.chartField J.le_chartField)
    (ERH.canonicalCMStageOver_isBaseChangeOf P s J.model.K J.le_modelK)
  obtain ⟨u, hu⟩ := exists_cmUnit_push_expMap J.chartField_le_modelK J.chartStage J.modelStage p hbc
  obtain ⟨m_c, hz_c⟩ := exists_isLieChart_of_isEtaleChart_zero (O := 𝓞 (P.E s))
    J.originCoords_isEtale J.origin_landsIn
  let z_m := New.pullChart p J.originCoords
  have hgen_comp : genericBase J.model.K ≫ specMap (ringOfIntegersIncl J.chartField_le_modelK) =
      Spec.map (ofHom (IntermediateField.inclusion J.chartField_le_modelK).toRingHom) ≫
        genericBase J.chartField := by
    rw [genericBase, genericBase, specMap, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 1
  have hz_m : IsLieChart J.modelStage.principal.group (genericBase J.model.K)
      (p.left ⁻¹ᵁ J.originOpen) z_m
      (fun a ↦ (m_c a).map (ofHom (IntermediateField.inclusion J.chartField_le_modelK).toRingHom)) :=
    hz_c.baseChange_of_comp hbc _ hgen_comp
  have hlat_m : lieLattice J.modelStage.principal.group z_m =
      Submodule.span (𝓞 J.model.K) (Set.range fun τ : P.Φ s ↦ (Pi.single τ 1 : P.Φ s → J.model.K)) := by
    let _ : Algebra J.chartField J.model.K := (IntermediateField.inclusion J.chartField_le_modelK).toAlgebra
    let p_ib : (Over.map (intBase J.chartField J.model.K)).obj J.modelStage.principal.group ⟶
        J.chartStage.principal.group := p
    have hbc_ib : IsGroupBaseChange (R := 𝓞 (P.E s)) (intBase J.chartField J.model.K) p_ib := hbc
    change lieLattice J.modelStage.principal.group (New.pullChart p_ib J.originCoords) = _
    rw [New.Arakelov.lieLattice_baseChange hbc_ib J.chartStage_powers.relativeDimension hz_c,
      lieLattice_originCoords_eq_stdLattice J]
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      refine Submodule.span_induction
        (p := fun v _ ↦ New.Arakelov.coordMap J.chartField J.model.K (P.Φ s) v ∈
          Submodule.span (𝓞 J.model.K) (Set.range fun τ : P.Φ s ↦ (Pi.single τ 1 : P.Φ s → J.model.K)))
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨τ, rfl⟩
        refine Submodule.subset_span ⟨τ, ?_⟩
        funext j; by_cases h : j = τ <;> simp [New.Arakelov.coordMap, h]
      · simp
      · intro v₁ v₂ _ _ hv₁ hv₂; rw [map_add]; exact Submodule.add_mem _ hv₁ hv₂
      · intro r v _ hv
        have hr : New.Arakelov.coordMap J.chartField J.model.K (P.Φ s) (r • v) =
            (algebraMap (𝓞 J.chartField) (𝓞 J.model.K) r) •
              New.Arakelov.coordMap J.chartField J.model.K (P.Φ s) v := by
          funext j
          change algebraMap J.chartField J.model.K (algebraMap (𝓞 J.chartField) J.chartField r * v j) =
            algebraMap (𝓞 J.model.K) J.model.K (algebraMap (𝓞 J.chartField) (𝓞 J.model.K) r) *
              algebraMap J.chartField J.model.K (v j)
          rw [map_mul]; rfl
        rw [hr]; exact Submodule.smul_mem _ _ hv
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨τ, rfl⟩
      refine Submodule.subset_span ⟨Pi.single τ 1, Submodule.subset_span ⟨τ, rfl⟩, ?_⟩
      funext j; by_cases h : j = τ <;> simp [h]
  have hdeg_m : ERH.MarkedCotangent.coordinateLatticeDegree (A := J.modelStage.principal.group) z_m = 0 := by
    have hz_m_int : letI : ModuleObj ℤ J.modelStage.principal.group := New.instModuleObjInt
        IsLieChart J.modelStage.principal.group (genericBase J.model.K)
          (p.left ⁻¹ᵁ J.originOpen) z_m (fun n : ℤ ↦ ((m_c (n : 𝓞 (P.E s))).map
            (ofHom (IntermediateField.inclusion J.chartField_le_modelK).toRingHom))) :=
      letI : ModuleObj ℤ J.modelStage.principal.group := New.instModuleObjInt
      ⟨hz_m.1, fun _ _ t ht ↦ ⟨(hz_m.2 ht).1, fun _ _ _ y hy ↦
        ⟨fun n ↦ by
          rw [show (n • y : Over.mk t ⟶ J.modelStage.principal.group) = (n : 𝓞 (P.E s)) • y from
            (Int.cast_smul_eq_zsmul (𝓞 (P.E s)) n y).symm]
          exact ((hz_m.2 ht).2 hy).1 (n : 𝓞 (P.E s)),
        ((hz_m.2 ht).2 hy).2⟩⟩⟩
    let _ : ModuleObj ℤ J.modelStage.principal.group := New.instModuleObjInt
    rw [ERH.MarkedCotangent.coordinateLatticeDegree_of_single_mem J.modelStage_powers.relativeDimension
      hz_m_int (fun τ ↦ hlat_m ▸ Submodule.subset_span ⟨τ, rfl⟩), hlat_m, AddSubgroup.relIndex_self]
    simp
  have hderiv_m (v : P.Φ s → ℂ) :
      J.modelStage.geometricChart.chart.coordinateDeriv z_m (fun q ↦ J.model.s_upper q.1 * v q.1) =
        (J.linearPartX.val.map J.model.K.val) *ᵥ (fun τ ↦ Φ τ ((u : 𝓞 (P.E s)) : P.E s) * v τ) := by
    let Lu : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
      cmActionFock (P.E s) Unit (u : 𝓞 (P.E s))
    have h0_in : LandsIn (J.chartStage.chart.point 0) J.originOpen := by
      rw [signedCharts_point_zero J.chartStage.chart]
      exact J.origin_landsIn.comp _
    have hpt_eq (w : P.Φ s × Unit → ℂ) (j : P.Φ s) :
        PointFn.ofSection (z_m j) (of ℂ) (J.modelStage.chart.point w) =
          PointFn.ofSection (J.originCoords j) (of ℂ) (J.chartStage.chart.point (Lu w)) := by
      rw [show PointFn.ofSection (z_m j) (of ℂ) (J.modelStage.chart.point w) =
          PointFn.ofSection (J.originCoords j) (of ℂ) (J.modelStage.chart.point w ≫ p.left) from
        New.ofSection_pull (p := p) (J.originCoords j) (of ℂ) (J.modelStage.chart.point w)]
      exact congrArg (PointFn.ofSection (J.originCoords j) (of ℂ)) (hu w)
    have hfd (j : P.Φ s) :
        fderiv ℂ (fun w ↦ PointFn.ofSection (z_m j) (of ℂ) (J.modelStage.chart.point w)) 0 =
          (fderiv ℂ (fun w ↦ PointFn.ofSection (J.originCoords j) (of ℂ)
            (J.chartStage.chart.point w)) 0).comp Lu := by
      have hfun : (fun w ↦ PointFn.ofSection (z_m j) (of ℂ) (J.modelStage.chart.point w)) =
          (fun w ↦ PointFn.ofSection (J.originCoords j) (of ℂ) (J.chartStage.chart.point w)) ∘ Lu :=
        funext fun w ↦ hpt_eq w j
      rw [hfun]
      have hana : AnalyticAt ℂ (fun w ↦ PointFn.ofSection (J.originCoords j) (of ℂ)
          (J.chartStage.chart.point w)) 0 :=
        ((J.chartStage.chart.holomorphic 0) (PointFn.isRegularOn_ofSection (J.originCoords j)) h0_in).2
      have hdiff : HasFDerivAt (fun w ↦ PointFn.ofSection (J.originCoords j) (of ℂ)
          (J.chartStage.chart.point w))
          (fderiv ℂ (fun w ↦ PointFn.ofSection (J.originCoords j) (of ℂ)
            (J.chartStage.chart.point w)) 0) (Lu 0) := by
        simpa using hana.differentiableAt.hasFDerivAt
      exact (hdiff.comp 0 Lu.hasFDerivAt).fderiv
    have hvec : Lu (fun q ↦ J.model.s_upper q.1 * v q.1) =
        fun q ↦ J.model.s_upper q.1 * (Φ q.1 ((u : 𝓞 (P.E s)) : P.E s) * v q.1) := by
      funext q; simp only [Lu, cmActionFock_apply]; ring
    rw [← coordinateDeriv_originCoords_eq_linearPartX J]
    funext j
    change fderiv ℂ (fun w ↦ PointFn.ofSection (z_m j) (of ℂ) (J.modelStage.chart.point w)) 0
        (fun q ↦ J.model.s_upper q.1 * v q.1) = _
    rw [hfd j, ContinuousLinearMap.comp_apply, hvec]
    rfl
  let F : IntermediateField ℚ ℂ := R.field ⊔ New.galoisClosureC (P.E s)
  have hNFF : NumberField F :=
    { to_finiteDimensional := IntermediateField.finiteDimensional_sup R.field (New.galoisClosureC (P.E s)) }
  have hRF : R.field ≤ F := le_sup_left
  have hKF : J.model.K ≤ F := R.extendsModel.trans hRF
  have hEF : New.galoisClosureC (P.E s) ≤ F := le_sup_right
  let embE : P.Φ s → (P.E s →+* F) := fun τ ↦
    { toFun := fun x ↦ ⟨Φ τ x, hEF (New.mem_galoisClosureC (P.E s) (Φ τ) x)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y) }
  have hembE (τ : P.Φ s) (x : P.E s) : (embE τ x : ℂ) = Φ τ x := rfl
  have hu_ne (τ : P.Φ s) : embE τ ((u : 𝓞 (P.E s)) : P.E s) ≠ 0 :=
    (map_ne_zero (embE τ)).2 (by exact_mod_cast (show (u : 𝓞 (P.E s)) ≠ 0 from u.ne_zero))
  let M_u : GL (P.Φ s) F :=
    mulDiagGL
      (Matrix.GeneralLinearGroup.map (IntermediateField.inclusion hKF).toRingHom J.linearPartX)
      (fun τ ↦ embE τ ((u : 𝓞 (P.E s)) : P.E s)) hu_ne
  have hMu_native (v : P.Φ s → ℂ) :
      M_u.val.map F.val *ᵥ v =
        J.modelStage.geometricChart.chart.coordinateDeriv z_m (fun q ↦ J.model.s_upper q.1 * v q.1) := by
    rw [hderiv_m v]
    have hmap : M_u.val.map F.val =
        (J.linearPartX.val.map J.model.K.val) *
          Matrix.diagonal (fun τ ↦ Φ τ ((u : 𝓞 (P.E s)) : P.E s)) := by
      ext i j
      simp only [M_u, mulDiagGL, Matrix.map_apply, Matrix.mul_diagonal,
        Matrix.GeneralLinearGroup.map_apply, map_mul]
      rfl
    rw [hmap, ← Matrix.mulVec_mulVec]
    congr 1; funext τ; simp [Matrix.mulVec_diagonal]
  let w_can := ERH.ConjugateHostEndpoint.canonicalChartCoords J.modelStage J.modelStage_powers
  have hw_can := ERH.ConjugateHostEndpoint.canonicalChart_isLieChart J.modelStage J.modelStage_powers
  let f_cc : (P.Φ s → J.model.K) ≃ₗ[J.model.K] (P.Φ s → J.model.K) :=
    New.Arakelov.chartChangeEquiv z_m hw_can hz_m (New.Arakelov.genDualBase_eq J.model.K)
  let G : Matrix (P.Φ s) (P.Φ s) J.model.K :=
    LinearMap.toMatrix' (f_cc : (P.Φ s → J.model.K) →ₗ[J.model.K] (P.Φ s → J.model.K))
  let H : Matrix (P.Φ s) (P.Φ s) J.model.K :=
    LinearMap.toMatrix' (f_cc.symm : (P.Φ s → J.model.K) →ₗ[J.model.K] (P.Φ s → J.model.K))
  have hGH : G * H = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]; congr 1; ext x : 1; simp
  have hHG : H * G = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]; congr 1; ext x : 1; simp
  have hMu_eq : M_u.val =
      G.map (IntermediateField.inclusion hKF).toRingHom *
        R.matrix.val.map (IntermediateField.inclusion hRF).toRingHom := by
    ext i j
    have hchain := New.Arakelov.fderiv_chart_eq_mulVec hw_can hz_m J.model.K.val.toRingHom
      J.modelStage.geometricChart.chart.expMap (J.modelStage.geometricChart.chart.holomorphic 0)
      (fun q ↦ J.model.s_upper q.1 * (Pi.single j (1 : ℂ) : P.Φ s → ℂ) q.1)
    have h1 := R.native (Pi.single j 1)
    have h2 := hMu_native (Pi.single j 1)
    have h_eq : (M_u.val.map F.val *ᵥ Pi.single j 1) i =
        ((G.map J.model.K.val.toRingHom) *ᵥ (R.matrix.val.map R.field.val *ᵥ Pi.single j 1)) i := by
      rw [h2, h1]; exact congrFun hchain i
    have hL : (M_u.val.map F.val *ᵥ Pi.single j 1) i = (M_u.val i j : ℂ) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hR : ((G.map J.model.K.val.toRingHom) *ᵥ (R.matrix.val.map R.field.val *ᵥ Pi.single j 1)) i =
        ((G.map (IntermediateField.inclusion hKF).toRingHom *
          R.matrix.val.map (IntermediateField.inclusion hRF).toRingHom) i j : ℂ) := by
      have hG' : G.map J.model.K.val.toRingHom =
          (G.map (IntermediateField.inclusion hKF).toRingHom).map F.val := by ext a b; rfl
      have hB' : R.matrix.val.map R.field.val =
          (R.matrix.val.map (IntermediateField.inclusion hRF).toRingHom).map F.val := by ext a b; rfl
      rw [hG', hB', Matrix.mulVec_mulVec, ← Matrix.map_mul]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    change (M_u.val i j : ℂ) =
      ((G.map (IntermediateField.inclusion hKF).toRingHom *
        R.matrix.val.map (IntermediateField.inclusion hRF).toRingHom) i j : ℂ)
    rw [← hL, ← hR]; exact h_eq
  have hper_m (ρ' : F →ₐ[ℚ] ℂ) :
      letI : ModuleObj ℤ J.modelStage.principal.group := New.instModuleObjInt
      IsPeriodDatum J.modelStage.principal.group z_m
        (ρ'.comp (IntermediateField.inclusion hKF)).toRingHom
        (Matrix.diagonal (R.scale (ρ'.comp (IntermediateField.inclusion hRF))) *
          (M_u.val.map ρ')⁻¹) 1 := by
    let ρ : R.field →ₐ[ℚ] ℂ := ρ'.comp (IntermediateField.inclusion hRF)
    let η : J.model.K →+* ℂ := (ρ'.comp (IntermediateField.inclusion hKF)).toRingHom
    have hη : (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom = η := rfl
    have hP_eq :
        (Matrix.diagonal (R.scale ρ) * (R.matrix.val.map ρ)⁻¹) * H.map η =
          Matrix.diagonal (R.scale ρ) * (M_u.val.map ρ')⁻¹ := by
      rw [Matrix.mul_assoc]; congr 1
      have hMuρ : M_u.val.map ρ' = G.map η * R.matrix.val.map ρ := by
        rw [hMu_eq, Matrix.map_mul]; congr 1
      have hinv : (R.matrix.val.map ρ)⁻¹ * H.map η * (M_u.val.map ρ') = 1 := by
        rw [hMuρ, Matrix.mul_assoc, ← Matrix.mul_assoc (H.map η), ← Matrix.map_mul, hHG,
          Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
        refine Matrix.nonsing_inv_mul _ ?_
        rw [isUnit_iff_ne_zero,
          show (R.matrix.val.map ρ).det = ρ R.matrix.val.det from (ρ.toRingHom.map_det R.matrix.val).symm]
        exact (map_ne_zero ρ).2 ((isUnit_iff_isUnit_det _).1 R.matrix.isUnit).ne_zero
      have hMu_det : IsUnit (M_u.val.map ρ').det := by
        rw [isUnit_iff_ne_zero,
          show (M_u.val.map ρ').det = ρ' M_u.val.det from (ρ'.toRingHom.map_det M_u.val).symm]
        exact (map_ne_zero ρ').2 ((isUnit_iff_isUnit_det _).1 M_u.isUnit).ne_zero
      have h2 := congrArg (· * (M_u.val.map ρ')⁻¹) hinv
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hMu_det, Matrix.mul_one, Matrix.one_mul] at h2
      exact h2
    have hper0 := R.period ρ
    rw [hη] at hper0
    have hchain_all (e : (P.Φ s → ℂ) →+ (Over.mk (New.Arakelov.complexBase η) ⟶ J.modelStage.principal.group))
        (he : HolomorphicAt (fun v ↦ (e v).left) 0) (v : P.Φ s → ℂ) (i : P.Φ s) :
        fderiv ℂ (fun x ↦ PointFn.ofSection (z_m i) (of ℂ) (e x).left) 0 v =
          ((G.map η).mulVec (fun j ↦ fderiv ℂ (fun x ↦ PointFn.ofSection (w_can j) (of ℂ) (e x).left) 0 v)) i :=
      congrFun (New.Arakelov.fderiv_chart_eq_mulVec hw_can hz_m η e he v) i
    let _ : ModuleObj ℤ J.modelStage.principal.group := New.instModuleObjInt
    obtain ⟨e, Λ, D, h_ker, h_surj, h_hol, h_fund, h_κ, h_der, h_rest⟩ := hper0
    refine ⟨e, Λ, D, h_ker, h_surj, h_hol, h_fund, h_κ, fun w i ↦ ?_, h_rest⟩
    rw [← hP_eq]
    rw [hchain_all e (h_hol 0)
      (((Matrix.diagonal (R.scale ρ) * (R.matrix.val.map ρ)⁻¹) * H.map η).mulVec w) i]
    have h_inner : (fun j ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (w_can j) (of ℂ) (e v).left) 0
        (((Matrix.diagonal (R.scale ρ) * (R.matrix.val.map ρ)⁻¹) * H.map η).mulVec w)) =
        (H.map η).mulVec w := by
      funext j; rw [← Matrix.mulVec_mulVec]; exact h_der ((H.map η).mulVec w) j
    have hGHη : G.map η * H.map η = 1 := by
      rw [← Matrix.map_mul, hGH, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [h_inner, Matrix.mulVec_mulVec, hGHη, Matrix.one_mulVec]
  have hz_m_int : letI : ModuleObj ℤ J.modelStage.principal.group := New.instModuleObjInt
      IsLieChart J.modelStage.principal.group (genericBase J.model.K)
        (p.left ⁻¹ᵁ J.originOpen) z_m (fun n : ℤ ↦ ((m_c (n : 𝓞 (P.E s))).map
          (ofHom (IntermediateField.inclusion J.chartField_le_modelK).toRingHom))) :=
    letI : ModuleObj ℤ J.modelStage.principal.group := New.instModuleObjInt
    ⟨hz_m.1, fun _ _ t ht ↦ ⟨(hz_m.2 ht).1, fun _ _ _ y hy ↦
      ⟨fun n ↦ by
        rw [show (n • y : Over.mk t ⟶ J.modelStage.principal.group) = (n : 𝓞 (P.E s)) • y from
          (Int.cast_smul_eq_zsmul (𝓞 (P.E s)) n y).symm]
        exact ((hz_m.2 ht).2 hy).1 (n : 𝓞 (P.E s)),
      ((hz_m.2 ht).2 hy).2⟩⟩⟩
  have hsum_F :=
    letI : ModuleObj ℤ J.modelStage.principal.group := New.instModuleObjInt
    ERH.MarkedCotangent.sum_avg_of_scaledPeriodDatum J.modelStage_powers.relativeDimension
      hz_m_int hKF M_u (fun ρ' ↦ R.scale (ρ'.comp (IntermediateField.inclusion hRF)))
      (fun ρ' i ↦ R.nonzero _ i) hper_m
  have hlhs_eq :
      ∑ τ : P.Φ s, avgOverComplexEmbs F (fun ρ' ↦
          Real.log (‖R.scale (ρ'.comp (IntermediateField.inclusion hRF)) τ‖ ^ 2)) =
        ∑ τ : P.Φ s, avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ‖ ^ 2)) :=
    Finset.sum_congr rfl fun τ _ ↦
      New.avgOverComplexEmbs_comap hRF (fun ρ ↦ Real.log (‖R.scale ρ τ‖ ^ 2))
  have hdet_Mu : M_u.val.det =
      IntermediateField.inclusion hKF J.linearPartX.val.det *
        ∏ τ : P.Φ s, embE τ ((u : 𝓞 (P.E s)) : P.E s) := by
    simp only [M_u, mulDiagGL, Matrix.det_mul, Matrix.det_diagonal]
    congr 1
    exact ((IntermediateField.inclusion hKF).toRingHom.map_det J.linearPartX.val).symm
  have hdet_X_ne : J.linearPartX.val.det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).1 J.linearPartX.isUnit).ne_zero
  have hnorm_Mu :
      (2 / (Module.finrank ℚ F : ℝ)) * Real.log |(Algebra.norm ℚ M_u.val.det : ℝ)| =
        (2 / (Module.finrank ℚ J.model.K : ℝ)) *
          Real.log |(Algebra.norm ℚ J.linearPartX.val.det : ℝ)| := by
    rw [hdet_Mu, map_mul, Rat.cast_mul, abs_mul,
      norm_prod_cmEmb_unit_eq_one embE hembE u, mul_one]
    have h1 := ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq
      ((map_ne_zero (IntermediateField.inclusion hKF)).2 hdet_X_ne)
    have h2 := ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq hdet_X_ne
    have hcomap : avgOverComplexEmbs F (fun ρ' ↦
          Real.log (‖ρ' (IntermediateField.inclusion hKF J.linearPartX.val.det)‖ ^ 2)) =
        avgOverComplexEmbs J.model.K (fun η ↦ Real.log (‖η J.linearPartX.val.det‖ ^ 2)) :=
      New.avgOverComplexEmbs_comap hKF (fun η ↦ Real.log (‖η J.linearPartX.val.det‖ ^ 2))
    rw [← h1, hcomap, h2]
  rw [hlhs_eq, hdeg_m, mul_zero, add_zero, hnorm_Mu, J.modelStage_faltingsHeight] at hsum_F
  linarith

/-- **EXACT `↔` Characterization of `hμ_det` on `J : ERH.JointStageRealization P s`:**
`hμ_det` holds on `J.canonicalScaledReciprocity.scale` **if and only if** the algebraic Jacobian
determinant of `J.model.X` satisfies
`(2 / [J.model.K : ℚ]) * Real.log |Nm_{J.model.K / ℚ} (det J.linearPartX)| = stageDiscrCorrection P s`! -/
theorem canonicalScaledReciprocity_detHeight_iff_log_norm_det_linearPartX
    {P : New.Parameters k} {s : ℕ} (J : JointStageRealization P s) :
    let R := J.canonicalScaledReciprocity
    letI : NumberField R.field := R.numberField
    (∑ τ : P.Φ s, avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ‖ ^ 2)) =
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s) ↔
    (2 / (Module.finrank ℚ J.model.K : ℝ)) *
        Real.log |(Algebra.norm ℚ J.linearPartX.val.det : ℝ)| =
      ERH.MarkedCotangent.stageDiscrCorrection P s := by
  dsimp only
  rw [J.sum_avg_canonicalScaledReciprocity_eq_log_norm_det_linearPartX]
  constructor <;> intro h <;> linarith

/-- **Exact universal identity connecting `det J.linearPartX` to the coordinate-line generators `β`
of `J.canonicalMarkedAxisLattice` (and unconditional `hμ_det` on primitive-normalised `t_prim`):**
combines `sum_avg_canonicalScaledReciprocity_eq_log_norm_det_linearPartX` with
`ERH.MarkedCotangent.exists_scaledReciprocity_axisGenerators_detHeight`! -/
theorem exists_axisGenerators_log_norm_det_linearPartX
    {P : New.Parameters k} {s : ℕ} (J : JointStageRealization P s) :
    let R := J.canonicalScaledReciprocity
    letI : NumberField R.field := R.numberField
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (hRF : R.field ≤ T) (β : P.Φ s → T),
      (∀ τ, β τ ≠ 0) ∧
      (∀ τ, Submodule.span (𝓞 T)
          ((IntermediateField.inclusion hRF) ''
            { c : R.field | Pi.single τ c ∈ J.canonicalMarkedAxisLattice }) =
          Submodule.span (𝓞 T) {β τ}) ∧
      (2 / (Module.finrank ℚ J.model.K : ℝ)) *
          Real.log |(Algebra.norm ℚ J.linearPartX.val.det : ℝ)| =
        ERH.MarkedCotangent.stageDiscrCorrection P s -
          (2 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (∏ τ, β τ) : ℝ)| ∧
      ∑ τ : P.Φ s, avgOverComplexEmbs T (fun ρ' ↦
          Real.log (‖ρ' (β τ) * R.scale (ρ'.comp (IntermediateField.inclusion hRF)) τ‖ ^ 2)) =
        2 * (Module.finrank P.F (P.E s) : ℝ) *
            (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
          ERH.MarkedCotangent.stageDiscrCorrection P s := by
  let R := J.canonicalScaledReciprocity
  let _ : NumberField R.field := R.numberField
  obtain ⟨T, hNFT, hRF, β, hβ0, hβ_span, _, hdet_R, hdet_prim⟩ :=
    ERH.MarkedCotangent.exists_scaledReciprocity_axisGenerators_detHeight
      J.modelStage J.modelStage_powers
      (ERH.ConjugateHostEndpoint.canonicalChart_isLieChart J.modelStage J.modelStage_powers) R
  have hX := J.sum_avg_canonicalScaledReciprocity_eq_log_norm_det_linearPartX
  refine ⟨T, hNFT, hRF, β, hβ0, hβ_span, ?_, hdet_prim⟩
  linarith

/-- **Flagship M1 `h_conj_yz` producer directly from `J : ∀ s, ERH.JointStageRealization P s`:**
produces the exact 3-part `h_conj_yz P` conjunction of `ERH.main_of_thetaModel_cubicalSections`
(`EndpointInputs.lean:311–324`) for `TM s := (J s).model` from ONLY:
1. the scalar norm identity `(2 / [(J s).model.K : ℚ]) * log |Nm (det (J s).linearPartX)| = stageDiscrCorrection P s`
   (ZERO `h_eig`, ZERO `canonicalMarkedAxisLattice`, ZERO `w`, ZERO `R.matrix`!), and
2. `h_const` (`carbon-21` `C-HEIGHT-SCALE` constancy on `(J s).canonicalScaledReciprocity.scale`)! -/
theorem conj_yz_of_log_norm_det_linearPartX_and_constancy
    (P : New.Parameters k) (J : ∀ s : ℕ, JointStageRealization P s)
    {s₁ : ℕ}
    (h_det_X : ∀ s : ℕ, s₁ ≤ s →
      (2 / (Module.finrank ℚ (J s).model.K : ℝ)) *
          Real.log |(Algebra.norm ℚ (J s).linearPartX.val.det : ℝ)| =
        ERH.MarkedCotangent.stageDiscrCorrection P s)
    (h_const : ∀ s : ℕ, s₁ ≤ s →
      let R := (J s).canonicalScaledReciprocity
      letI : NumberField R.field := R.numberField
      ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₁‖ ^ 2)) =
          avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₂‖ ^ 2))) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) := by
  let R (s : ℕ) := (J s).canonicalScaledReciprocity
  refine ⟨fun s ↦ (R s).field, fun s ↦ (R s).numberField,
    fun s η τ ↦ Real.log (‖(R s).scale η τ‖ ^ 2),
    fun s hs τ₁ τ₂ ↦ h_const s hs τ₁ τ₂,
    fun s hs ↦ ((J s).canonicalScaledReciprocity_detHeight_iff_log_norm_det_linearPartX).2 (h_det_X s hs),
    fun s _ ↦ (R s).raw⟩

end ERH.JointStageRealization
