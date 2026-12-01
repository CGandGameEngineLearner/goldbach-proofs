import New.Derivatives.Vacuum.MarkedConjugateFockPairing

/-! # Transporting the native trace-one Picard identity along the coefficient embedding -/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open scoped Classical MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {K R : Type} [Field K] [Ring R] {G : Over (Spec (of (𝓞 K)))} [IsAbelianScheme G]
    [ModuleObj R G] {ι η : K →+* ℂ}

/-- A native algebraic graph law transports to the conjugate fibre with the
same integral endomorphism. Neither the field automorphism nor the induced
comparison of the two complex fibres needs to be holomorphic. -/
theorem conjugate_scalar_graph {I V V' : Type} [FinComplexSpace V] [FinComplexSpace V']
    (L : LineBundle G.left I) (σ : ℂ ≃+* ℂ) (hη : σ.toRingHom.comp ι = η)
    (u : Uniformisation ((Over.pullback (complexBase ι)).obj G) V)
    (v : Uniformisation ((Over.pullback (complexBase η)).obj G) V')
    (a : R) (A : V →L[ℂ] V) (B : V' →L[ℂ] V')
    (src : ∀ z, u.expMap (A z) = a • u.expMap z)
    (dst : ∀ z, v.expMap (B z) = a • v.expMap z)
    (law : let t := atGeneric (O := ℂ) u.expMap
      let C : Pic ((Over.pullback (complexBase ι)).obj G).left := (L.pull ((Over.mapPullbackAdj (complexBase ι)).counit.app G).left).picClass
      ∃ b c, (∀ z, t (A z) = t z ≫ b) ∧ (∀ z, t (z + A z) = t z ≫ c) ∧ C+C+C.pull b = C.pull c) :
    let t := atGeneric (O := ℂ) v.expMap
    let C : Pic ((Over.pullback (complexBase η)).obj G).left := (L.pull ((Over.mapPullbackAdj (complexBase η)).counit.app G).left).picClass
    ∃ b c, (∀ z, t (B z) = t z ≫ b) ∧ (∀ z, t (z + B z) = t z ≫ c) ∧ C+C+C.pull b = C.pull c := by
  subst η
  let δ := specMap σ.toRingHom
  let h := isGroupBaseChange_counit (A := G) (O := R) (complexBase ι)
  let h' := isGroupBaseChange_counit (A := G) (O := R) (complexBase (σ.toRingHom.comp ι))
  obtain ⟨f,H,fac⟩ := h.exists_comparison h' δ (Spec.map_comp _ _).symm
  have : IsIso δ := (Scheme.Spec.mapIso σ.toCommRingCatIso.op).isIso_hom
  have : IsIso f.left := H.isPullback.isIso_fst_of_isIso
  obtain ⟨b,c,hb,hc,pic⟩ := law
  have pre (z : V') : ∃ x, (v.expMap z).left ≫ f.left = δ ≫ (u.expMap x).left := by
    let p : ComplexPoint ((Over.pullback (complexBase ι)).obj G) :=
      Over.homMk (inv δ ≫ (v.expMap z).left ≫ f.left) (by
        change inv δ ≫ _ ≫ f.left ≫ _ = 𝟙 _
        rw [f.w]
        change inv δ ≫ (v.expMap z).left ≫ _ ≫ δ = _
        rw [← Category.assoc (v.expMap z).left, Over.w]
        simp)
    obtain ⟨x,hx⟩ := u.surjective p
    exact ⟨x, by rw [hx]; simp [p]⟩
  have scalarProjection (r : R) (z : V') :
      (r • v.expMap z).left ≫ f.left = (v.expMap z).left ≫ f.left ≫ (r • 𝟙 ((Over.pullback (complexBase ι)).obj G)).left := by
    have hr := H.pointEquiv.map_smul r (v.expMap z)
    calc
      _ = (r • H.pointEquiv (v.expMap z)).left := congrArg Over.Hom.left hr
      _ = (H.pointEquiv (v.expMap z)).left ≫ (r • 𝟙 ((Over.pullback (complexBase ι)).obj G)).left := by
        rw [← Over.comp_left, ModuleObj.comp_smul, Category.comp_id]
      _ = _ := Category.assoc ..
  have transport (r : R) (T : V → V) (T' : V' → V') (m)
      (hu : ∀ z, u.expMap (T z) = r • u.expMap z) (hv : ∀ z, v.expMap (T' z) = r • v.expMap z)
      (hm : ∀ z, (u.expMap (T z)).left = (u.expMap z).left ≫ m) (z : V') :
      (v.expMap (T' z)).left = (v.expMap z).left ≫ f.left ≫ m ≫ inv f.left := by
    obtain ⟨x,hx⟩ := pre z
    apply (cancel_mono f.left).mp
    rw [hv, scalarProjection, ← Category.assoc, hx, Category.assoc]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc (v.expMap z).left, hx, Category.assoc, ← hm, hu]
    congr 1
    simp [← Over.comp_left]
  intro t C
  refine ⟨f.left ≫ b ≫ inv f.left, f.left ≫ c ≫ inv f.left,
    transport a A B b src dst hb, transport (1+a) (fun z ↦ z+A z) (fun z ↦ z+B z) c (fun z ↦ ?_) (fun z ↦ ?_) hc,?_⟩
  · simp [src,add_smul]
  · exact (map_add v.expMap z (B z)).trans (by rw [dst,add_smul,one_smul])
  · let L₀ := (L.pull ((Over.mapPullbackAdj (complexBase ι)).counit.app G).left).picClass
    have base : C = L₀.pull f.left := by simp only [C,L₀,← Pic.pull_picClass, ← Pic.pull_comp,fac]
    rw [base]
    have hp := congrArg (Pic.pull f.left) pic
    simp only [map_add, ← Pic.pull_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id, L₀] at hp ⊢
    exact hp

end ERH.VacuumDescent.CubicalFibreModel
