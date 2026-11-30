import Lib.GroupScheme.Raynaud.CotangentPoints
import Lib.GroupScheme.Raynaud.KernelTangentCoordinates

/-! # The integral chart quotient of the cotangent of an ideal kernel

Square-zero points on the kernel are precisely the tangent columns killed
by the matrices of the ideal. Testing on module-valued infinitesimals
identifies the entire integral cotangent, including its torsion.
-/

noncomputable section

namespace New.Raynaud

open CategoryTheory CategoryTheory.Over AlgebraicGeometry CommRingCat Matrix TrivSqZeroExt

variable {R O ι M N : Type} [CommRing R] [CommRing O] [Fintype ι] [DecidableEq ι]
  {A : Over (Spec (CommRingCat.of R))} [AddObj A] [ModuleObj O A]
  {C : CommAlgCat R} [AddObj (specOver R C)] {j : specOver R C ⟶ A}
  [IsAdditive j] [Mono j] {I : Ideal O}
  {U : A.left.Opens} {z : ι → Γ(A.left, U)} {m : O → Matrix ι ι R}
  [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N]

private theorem infinitesimal_iff {D E : Type} [CommRing D] [CommRing E]
    [Algebra R D] [Algebra R E] (φ : D →ₐ[R] E) {X : Over (Spec (CommRingCat.of R))}
    [AddObj X] (y : specOver R D ⟶ X) :
    IsInfinitesimal (ofHom φ.toRingHom) y ↔ specOver.map φ ≫ y = 0 := by
  let e : mk (Spec.map (ofHom φ.toRingHom) ≫ (specOver R D).hom) ≅ specOver R E :=
    Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (specOver.map φ).w.symm)
  have he : e.hom ≫ specOver.map φ = homMk (Spec.map (ofHom φ.toRingHom)) := by
    ext
    exact Category.id_comp _
  rw [IsInfinitesimal, ← he, Category.assoc, ← cancel_epi e.hom, comp_zero]

private abbrev kernelOmega (R : Type) [CommRing R] (C : CommAlgCat R) [AddObj (specOver R C)] :=
  (sectionIdeal (affineCounit R C)).Cotangent

private def tangentPoint (L : kernelOmega R C →ₗ[R] M) :
    specOver R (TrivSqZeroExt R M) ⟶ specOver R C :=
  specOver.map (squareZeroPoint (affineCounit R C) L)

omit [Mono j] in
private theorem tangentPoint_inf (L : kernelOmega R C →ₗ[R] M) :
    IsInfinitesimal (ofHom (fstHom R R M).toRingHom) (tangentPoint L ≫ j) := by
  rw [infinitesimal_iff, ← Category.assoc, tangentPoint, specOver.map_comp]
  change specOver.map (affineCounit R C) ≫ j = 0
  simp

private theorem tangentPoint_natural (L : kernelOmega R C →ₗ[R] M) (g : M →ₗ[R] N) :
    specOver.map (TrivSqZeroExt.map g) ≫ tangentPoint L = tangentPoint (g.comp L) := by
  rw [tangentPoint, specOver.map_comp, squareZeroPoint_comp]
  rfl

private theorem existsUnique_tangentPoint (y : specOver R (TrivSqZeroExt R M) ⟶ specOver R C)
    (hy : IsInfinitesimal (ofHom (fstHom R R M).toRingHom) (y ≫ j)) :
    ∃! L : kernelOmega R C →ₗ[R] M, tangentPoint L = y := by
  obtain ⟨f, hf⟩ : ∃ f : C →ₐ[R] TrivSqZeroExt R M, specOver.map f = y :=
    specOver.map_bijective.surjective y
  let π := fstHom R R M
  have hz : (specOver.map π ≫ y) ≫ j = 0 :=
    (Category.assoc ..).trans ((infinitesimal_iff π _).mp hy)
  have red : specOver.map π ≫ y = 0 :=
    (cancel_mono j).mp (hz.trans (AddMonObj.zero_comp j).symm)
  have reduced : specOver.map (π.comp f) = specOver.map (affineCounit R C) := by
    rw [← specOver.map_comp, hf, red, spec_affineCounit]
  obtain ⟨L, hL, onlyL⟩ := existsUnique_squareZeroPoint (affineCounit R C) f
    (specOver.map_bijective.injective reduced)
  refine ⟨L, ?_, fun L' h' ↦ onlyL L' (specOver.map_bijective.injective (h'.trans hf.symm))⟩
  change specOver.map (squareZeroPoint (affineCounit R C) L) = y
  rw [hL, hf]

private def chartColumn (j : specOver R C ⟶ A) (z : ι → Γ(A.left, U))
    (L : kernelOmega R C →ₗ[R] M) : ι → M :=
  fun i ↦ (tangentCoords z (tangentPoint L ≫ j) i).snd

omit [DecidableEq ι] [Mono j] in
private theorem chartColumn_natural (H : IsLieChart A (𝟙 _) U z m)
    (L : kernelOmega R C →ₗ[R] M) (g : M →ₗ[R] N) :
    chartColumn j z (g.comp L) = g ∘ chartColumn j z L := by
  have ht := H.zero_landsIn (φ := ofHom (algebraMap R (TrivSqZeroExt R M))) (Category.comp_id _)
  have hn := IsEtaleChart.tangentCoords_comp (z := z) ht (tangentPoint_inf (j := j) L)
    (specOver.map (TrivSqZeroExt.map g)) rfl
  rw [← Category.assoc, tangentPoint_natural] at hn
  exact funext fun i ↦ (congrArg TrivSqZeroExt.snd (congrFun hn i)).trans (snd_map _ _)

omit [DecidableEq ι] [Mono j] in
private theorem tangentCoords_tangentPoint (H : IsLieChart A (𝟙 _) U z m)
    (L : kernelOmega R C →ₗ[R] M) :
    tangentCoords z (tangentPoint L ≫ j) = fun i ↦ inr (chartColumn j z L i) := by
  have ht := H.zero_landsIn (φ := ofHom (algebraMap R (TrivSqZeroExt R M))) (Category.comp_id _)
  funext i
  apply TrivSqZeroExt.ext
  · exact IsEtaleChart.map_tangentCoords_eq_zero (z := z) ht (tangentPoint_inf L) i
  · rfl

omit [DecidableEq ι] in
private theorem matrix_inr (a : Matrix ι ι R) (v : ι → M) :
    a.map (algebraMap R (TrivSqZeroExt R M)) *ᵥ (fun i ↦ inr (v i)) =
      fun i ↦ inr (Fintype.linearCombination R v (a i)) := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, algebraMap_eq_inl, inl_mul_inr,
    Fintype.linearCombination_apply, inr_sum]

omit [DecidableEq ι] [Mono j] in
private theorem chartColumn_scalar (H : IsLieChart A (𝟙 _) U z m)
    (L : kernelOmega R C →ₗ[R] M) (a : O) (f : C →ₐ[R] C)
    (hf : (affineCounit R C).comp f = affineCounit R C)
    (compat : specOver.map f ≫ j = a • j) (i : ι) :
    chartColumn j z (L.comp (sectionMap (affineCounit R C) f hf)) i =
      Fintype.linearCombination R (chartColumn j z L) (m a i) := by
  have pre : tangentPoint (L.comp (sectionMap (affineCounit R C) f hf)) ≫ j =
      a • (tangentPoint L ≫ j) := by
    rw [← ModuleObj.comp_smul, ← compat, ← Category.assoc]
    congr 1
    unfold tangentPoint
    rw [specOver.map_comp, squareZeroPoint_precomp]
  have eq := H.tangentCoords_smul (φ := ofHom (algebraMap R (TrivSqZeroExt R M)))
    (Category.comp_id _) (tangentPoint_inf (j := j) L) a
  rw [← pre, tangentCoords_tangentPoint H (L := L)] at eq
  change _ = (m a).map (algebraMap R (TrivSqZeroExt R M)) *ᵥ _ at eq
  rw [matrix_inr] at eq
  exact congrArg TrivSqZeroExt.snd (congrFun eq i)

omit [DecidableEq ι] [Mono j] in
private theorem column_killed (h : RepresentsIdealKernel I j) (H : IsLieChart A (𝟙 _) U z m)
    (L : kernelOmega R C →ₗ[R] M) (a : I) (i : ι) :
    Fintype.linearCombination R (chartColumn j z L) (m a.val i) = 0 := by
  let y := tangentPoint L ≫ j
  have hk := (Submodule.mem_torsionBySet_iff _ _).mp ((h y).mp ⟨_, rfl⟩) a
  have eq := H.tangentCoords_smul (φ := ofHom (algebraMap R (TrivSqZeroExt R M)))
    (Category.comp_id _) (tangentPoint_inf (j := j) L) a.val
  rw [show a.val • (tangentPoint L ≫ j) = 0 from hk, tangentCoords_zero,
    tangentCoords_tangentPoint H] at eq
  change 0 = (m a.val).map (algebraMap R (TrivSqZeroExt R M)) *ᵥ _ at eq
  rw [matrix_inr] at eq
  exact (congrArg TrivSqZeroExt.snd (congrFun eq i)).symm

omit [DecidableEq ι] in
private theorem existsUnique_chartColumn (h : RepresentsIdealKernel I j) (H : IsLieChart A (𝟙 _) U z m)
    (v : ι → M) (hv : ∀ (a : I) (i : ι), Fintype.linearCombination R v (m a.val i) = 0) :
    ∃! L : kernelOmega R C →ₗ[R] M, chartColumn j z L = v := by
  let φ := ofHom (algebraMap R (TrivSqZeroExt R M))
  let ψ := ofHom (fstHom R R M).toRingHom
  have hm (a : I) : (m a.val).map φ *ᵥ (fun i ↦ inr (v i)) = 0 := by
    change (m a.val).map (algebraMap R (TrivSqZeroExt R M)) *ᵥ _ = _
    rw [matrix_inr]
    ext i <;> simp [hv]
  have lift : ∃! y : specOver R (TrivSqZeroExt R M) ⟶ specOver R C,
      IsInfinitesimal ψ (y ≫ j) ∧ tangentCoords z (y ≫ j) = (fun i ↦ inr (v i)) := by
    have ht := H.zero_landsIn (φ := φ) (Category.comp_id _)
    obtain ⟨y, ⟨hy, eq⟩, unique⟩ := H.isEtaleChart.existsUnique_tangentCoords_eq ht
      (ψ := ψ) inferInstance (fun i ↦ inr (v i)) (fun _ ↦ rfl)
    have tors : y ∈ Submodule.torsionBySet O _ I := by
      apply (Submodule.mem_torsionBySet_iff _ _).mpr
      intro a
      apply H.isEtaleChart.eq_zero_of_tangentCoords_eq_zero ht (hy.smul a.val)
      rw [H.tangentCoords_smul (φ := φ) (Category.comp_id _) hy, eq, hm]
    obtain ⟨y', e⟩ := (h y).mpr tors
    refine ⟨y', ?_, fun y'' he ↦ (cancel_mono j).mp ((unique _ he).trans e.symm)⟩
    exact ⟨e.symm ▸ hy, e.symm ▸ eq⟩
  obtain ⟨y, ⟨hy, coords⟩, uniq⟩ := lift
  obtain ⟨L, hL, onlyL⟩ := existsUnique_tangentPoint (j := j) y hy
  refine ⟨L, funext fun i ↦ ?_, fun L' hl ↦ onlyL _ (uniq _ ⟨tangentPoint_inf _, ?_⟩)⟩
  · change (tangentCoords z (tangentPoint L ≫ j) i).snd = _
    rw [hL, coords]
    rfl
  · rw [tangentCoords_tangentPoint H, hl]

/-- The submodule generated by the rows of all the tangent matrices of the
ideal. Its quotient is the ambient cotangent modulo the cotangent action of
that ideal, whether or not the ideal has a global generator. -/
def chartIdealRelations (I : Ideal O) (m : O → Matrix ι ι R) : Submodule R (ι → R) :=
  Submodule.span R (Set.range fun ai : I × ι ↦ m ai.1.val ai.2)

private abbrev rightModule (P : Type) [AddCommGroup P] [Module R P] : Module Rᵐᵒᵖ P :=
  Module.compHom P ((RingHom.id R).fromOpposite fun a b ↦ mul_comm a b)

private theorem linearCombination_generators (S : Submodule R (ι → R)) (w : ι → R) :
    Fintype.linearCombination R (fun i ↦ S.mkQ (Pi.single i 1)) w = S.mkQ w := by
  rw [Fintype.linearCombination_apply]
  simp_rw [← map_smul]
  rw [← map_sum]
  congr 1
  ext i
  simp [Pi.single_apply]

/-- The integral cotangent of the specified closed ideal kernel is the
quotient of the ambient chart cotangent by the images of the ideal on it. -/
theorem RepresentsIdealKernel.exists_cotangentChartEquiv (h : RepresentsIdealKernel I j)
    (H : IsLieChart A (𝟙 _) U z m) :
    ∃ e : (sectionIdeal (affineCounit R C)).Cotangent ≃ₗ[R] ((ι → R) ⧸ chartIdealRelations I m),
      ∀ (a : O) (f : C →ₐ[R] C) (hf : (affineCounit R C).comp f = affineCounit R C),
        specOver.map f ≫ j = a • j → ∀ i : ι,
          sectionMap (affineCounit R C) f hf (e.symm ((chartIdealRelations I m).mkQ (Pi.single i 1))) =
            e.symm ((chartIdealRelations I m).mkQ (m a i)) := by
  let Ω := kernelOmega R C
  let S := chartIdealRelations I m
  let Q := (ι → R) ⧸ S
  let : Module Rᵐᵒᵖ Ω := rightModule (R := R) Ω
  let : IsCentralScalar R Ω := ⟨fun _ _ ↦ rfl⟩
  let : Module Rᵐᵒᵖ Q := rightModule (R := R) Q
  let : SMul Rᵐᵒᵖ Q := (rightModule (R := R) Q).toSMul
  let : IsCentralScalar R Q := ⟨fun _ _ ↦ rfl⟩
  let coord := chartColumn j z (LinearMap.id : Ω →ₗ[R] Ω)
  let basis (i : ι) : Q := S.mkQ (Pi.single i 1)
  have killed (a : I) (i : ι) : Fintype.linearCombination R basis (m a.val i) = 0 := by
    rw [linearCombination_generators, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨(a,i), rfl⟩
  obtain ⟨L, hL, -⟩ := existsUnique_chartColumn h H basis killed
  let T : Q →ₗ[R] Ω := S.liftQ (Fintype.linearCombination R coord) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,i⟩,rfl⟩
    exact column_killed h H LinearMap.id a i)
  have den (i : ι) : T (basis i) = coord i := by
    change Fintype.linearCombination R coord (Pi.single i 1) = _
    simp
  have idQ : L.comp T = LinearMap.id := by
    apply S.quot_hom_ext
    intro x
    change L (Fintype.linearCombination R coord x) = S.mkQ x
    rw [← linearCombination_generators S x, Fintype.linearCombination_apply, map_sum,
      Fintype.linearCombination_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    congr 1
    exact (congrFun (chartColumn_natural (j := j) H (LinearMap.id : Ω →ₗ[R] Ω) L) i).symm.trans
      (congrFun hL i)
  have idΩ : T.comp L = LinearMap.id := by
    have eq := existsUnique_chartColumn h H coord (column_killed h H LinearMap.id)
    apply eq.unique _ rfl
    rw [chartColumn_natural H, hL]
    exact funext den
  refine ⟨LinearEquiv.ofLinearMap L T idQ idΩ, ?_⟩
  intro a f hf compat i
  let u := sectionMap (affineCounit R C) f hf
  change u (T (basis i)) = Fintype.linearCombination R coord (m a i)
  rw [den]
  have natural := congrFun (chartColumn_natural (j := j) H (LinearMap.id : Ω →ₗ[R] Ω) u) i
  exact natural.symm.trans (chartColumn_scalar (j := j) H LinearMap.id a f hf compat i)

/-- The integral quotient in a chosen chart. -/
theorem RepresentsIdealKernel.nonempty_cotangentChartEquiv (h : RepresentsIdealKernel I j)
    (H : IsLieChart A (𝟙 _) U z m) :
    Nonempty ((sectionIdeal (affineCounit R C)).Cotangent ≃ₗ[R]
      ((ι → R) ⧸ chartIdealRelations I m)) := by
  obtain ⟨e, _⟩ := h.exists_cotangentChartEquiv H
  exact ⟨e⟩

end New.Raynaud
