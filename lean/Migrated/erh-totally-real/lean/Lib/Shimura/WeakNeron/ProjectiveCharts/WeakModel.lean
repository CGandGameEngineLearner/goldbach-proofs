import Lib.Shimura.WeakNeron.ProjectiveCharts.Affine
import Lib.Shimura.WeakNeron.Charts.AffineChart
import Lib.Shimura.WeakNeron.Charts.IrreducibleFibre
import Lib.Shimura.WeakNeron.Smoothening.Cover

/-! # Weak Néron families on smooth projective generic fibres -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct
namespace New.WeakNeron

private theorem sp_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    specMap g ≫ specMap f = specMap (g.comp f) := (Spec.map_comp _ _).symm

private theorem range_subset {V : Type} [CommRing V] [IsLocalRing V] {Y Z : Scheme.{0}} (b : Spec (.of V) ⟶ Y) (g : Z ⟶ Y)
    [IsOpenImmersion g] (h : b (IsLocalRing.closedPoint V) ∈ Set.range g) : Set.range b ⊆ Set.range g := by
  rintro _ ⟨y, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint y).map b.continuous).mem_open g.isOpenEmbedding.isOpen_range h

/-- Every smooth projective generic fibre has a weak Néron family
of smooth separated models with irreducible special fibre. -/
theorem exists_weakNeron (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (hperf : PerfectField (IsLocalRing.ResidueField R))
    (A : Over (Spec (.of K))) (hsm : Smooth A.hom) {ι : Type} [Finite ι]
    {H : LineBundle A.left ι} (hproj : H.IsProjEmbedding A.hom) :
    ∃ (n : ℕ) (M : Fin n → Model R A), (∀ i, (M i).Irr) ∧ HasWeakNeronLifting M := by
  classical
  let _ := Fintype.ofFinite ι
  have : IsProper A.hom := hproj.isProper
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨B, _, _, u, hB, hpt⟩ := exists_affine R K A.hom hproj
  have hs : ∀ i, Algebra.Smooth R (Localization.Away (algebraMap R (B i) π)) := fun i => by
    obtain ⟨-, -, h₃, h₄⟩ := hB i
    have h₅ : Smooth (specMap (algebraMap K (TensorProduct R K (B i)))) := by rw [← h₄]; infer_instance
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at h₅
    have := RingHom.smooth_algebraMap.mp h₅
    exact smooth_away R K hπ (B i)
  have h₁ := fun i => by
    have := (hB i).1
    have := (hB i).2.1
    exact smooth_flat_algebra_finite_cover_decomp R K π hπ hperf (B i) (hs i)
  choose n C instR instA φ hC hlift using h₁
  have h₂ := fun i k => exists_scheme_model_of_affine_smooth_chart R K A hsm inferInstance inferInstance (C i k) (hC i k).1
    (specMap (Algebra.TensorProduct.map (AlgHom.id K K) (φ i k)).toRingHom ≫ u i)
    (by have := (hC i k).2; have := (hB i).2.2.1; infer_instance)
    (by
      rw [Category.assoc, (hB i).2.2.2, sp_comp]
      exact congrArg specMap (AlgHom.comp_algebraMap (Algebra.TensorProduct.map (AlgHom.id K K) (φ i k))))
  choose M g hg₁ hg₂ hg₃ hg₄ using h₂
  choose p N q hN hcov using fun i k => exists_cover_model_irreducible_specialFibre R K A (M i k)
  let e := Fintype.equivFin (Σ (i : ι) (k : Fin (n i)), Fin (p i k))
  refine ⟨_, fun t => N (e.symm t).1 (e.symm t).2.1 (e.symm t).2.2, fun t => (hN _ _ _).1, ?_⟩
  intro V L _ _ _ _ _ _ _ hmax a ha
  suffices h : ∃ i k l, ∃ b : Spec (.of V) ⟶ (N i k l).Y.left, b ≫ (N i k l).Y.hom = specMap (algebraMap R V) ∧
      specMap (algebraMap V L) ≫ b = a ≫ (N i k l).j by
    obtain ⟨i, k, l, h⟩ := h
    refine ⟨e ⟨i, k, l⟩, ?_⟩
    beta_reduce
    rw [e.symm_apply_apply]
    exact h
  have hunr : Unr π V := by
    refine ⟨inferInstance, inferInstance, ?_⟩
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← hmax, hπ.maximalIdeal_eq, Ideal.map_span,
      Set.image_singleton]
  obtain ⟨i, b, ψ, hψ, hb⟩ := hpt V L a ha
  obtain ⟨k, c, hc⟩ := hlift i V b hunr
  have hb₀ : (specMap c.toRingHom ≫ g i k) ≫ (M i k).Y.hom = specMap (algebraMap R V) := by
    rw [Category.assoc, hg₂, sp_comp]
    exact congrArg specMap (AlgHom.comp_algebraMap c)
  have hgen : specMap (algebraMap V L) ≫ specMap c.toRingHom ≫ g i k = a ≫ (M i k).j := by
    let _ : Algebra R L := ((algebraMap V L).comp (algebraMap R V)).toAlgebra
    have : IsScalarTower R V L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let ψ₀ : TensorProduct R K (B i) →ₐ[R] L := ⟨ψ, fun x => by
      have := hb (algebraMap R _ x)
      rw [AlgHom.commutes] at this
      refine Eq.trans (congrArg ψ ?_) this
      exact ((Algebra.TensorProduct.includeRight : B i →ₐ[R] TensorProduct R K (B i)).commutes x).symm⟩
    let ψ' : TensorProduct R K (C i k) →ₐ[R] L := Algebra.TensorProduct.lift
      (ψ₀.comp Algebra.TensorProduct.includeLeft) ((IsScalarTower.toAlgHom R V L).comp c) fun _ _ => Commute.all _ _
    have e₁ : ψ'.toRingHom.comp (Algebra.TensorProduct.map (AlgHom.id K K) (φ i k)).toRingHom = ψ := by
      refine RingHom.ext fun x => ?_
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add (f := _), hx, hy]
      | tmul x y =>
        have h₅ : c (φ i k y) = b y := congrArg (fun q => q y) hc
        show ψ' (x ⊗ₜ φ i k y) = _
        rw [Algebra.TensorProduct.lift_tmul]
        show ψ (x ⊗ₜ 1) * algebraMap V L (c (φ i k y)) = _
        rw [h₅, ← hb, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
    have e₂ : ψ'.toRingHom.comp (Algebra.TensorProduct.includeRight : C i k →ₐ[R] TensorProduct R K (C i k)).toRingHom =
        (algebraMap V L).comp c.toRingHom := by
      refine RingHom.ext fun x => ?_
      show ψ' (1 ⊗ₜ x) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, _root_.one_mul]
      rfl
    rw [← Category.assoc, sp_comp, ← e₂, ← sp_comp, Category.assoc, hg₃, ← Category.assoc, ← Category.assoc,
      sp_comp, e₁, hψ]
  have hsp : (specMap c.toRingHom ≫ g i k) (IsLocalRing.closedPoint V) ∈ (M i k).sp := by
    change ((specMap c.toRingHom ≫ g i k) ≫ (M i k).Y.hom) (IsLocalRing.closedPoint V) = _
    rw [hb₀]
    have : IsLocalHom (algebraMap R V) := by
      apply ((IsLocalRing.local_hom_tfae (algebraMap R V)).out 1 3).2
      exact hmax.le
    exact IsLocalRing.comap_closedPoint (algebraMap R V)
  obtain ⟨l, hl⟩ := hcov i k _ hsp
  obtain ⟨-, hq, hj⟩ := hN i k l
  have hfac := IsOpenImmersion.lift_fac (q i k l).left _ (range_subset _ _ hl)
  refine ⟨i, k, l, IsOpenImmersion.lift (q i k l).left _ (range_subset _ _ hl), ?_, ?_⟩
  · rw [← Over.w (q i k l), ← Category.assoc, hfac, hb₀]
  · rw [← cancel_mono (q i k l).left, Category.assoc, hfac, Category.assoc, hj, hgen]

end New.WeakNeron
