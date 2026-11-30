import Lib.Shimura.AbelianScheme.CMRationalDivisionPoints
import New.Derivatives.Vacuum.AlgebraicThetaPowers

/-! # Algebraizing an injective linear map between marked complex tori -/

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open New New.Variety New.ThetaTori Over AddMonObj
namespace ERH.VacuumDescent.CubicalFibreModel

/-- An injective complex-linear map carrying periods to periods gives an algebraic
homomorphism between projective abelian varieties with parallelogram embeddings.
The two projective polarizations can have different types. -/
theorem exists_hom_of_period_map {V W I J : Type} [FinComplexSpace V] [FinComplexSpace W]
    [Finite I] [Finite J] {A B : Over (Spec (.of ℂ))} [IsAbelianScheme A] [IsAbelianScheme B]
    (u : Uniformisation A V) (v : Uniformisation B W)
    {L : LineBundle A.left I} (emb : L.IsProjEmbedding A.hom) (par : L.picClass.ParallelogramLaw)
    {N : LineBundle B.left J} (emb' : N.IsProjEmbedding B.hom) (par' : N.picClass.ParallelogramLaw)
    (F : V →L[ℂ] W) (inj : Function.Injective F) (maps : ∀ z ∈ u.lattice, F z ∈ v.lattice) :
    ∃ h : A ⟶ B, IsAdditive h ∧ ∀ z, u.expMap z ≫ h = v.expMap (F z) := by
  classical
  obtain ⟨_, _, _, aux, _⟩ := u.appell_humbert emb par
  obtain ⟨H, ψ, a, target, pos⟩ := v.appell_humbert emb' par'
  let t (z : V) := atGeneric (O := ℂ) v.expMap (F z)
  have pulled := target.pull (e' := t) (f := 𝟙 _) F (fun _ ↦ (Category.comp_id _).symm) maps
  have : IsPosRiemann (H.pullForm F) := ⟨fun x hx ↦ by
    simpa [riemannForm_pullForm] using pos.riemannForm_pos (F x) ((map_ne_zero_iff F inj).mpr hx)⟩
  obtain ⟨K, _, M, b, alg, full⟩ := exists_algebraic_theta_power u aux par pulled.isAppellHumbert 2 (by decide)
  let readings (z : V) (j : Fin 2 → J) := ∏ i, a (F z) (j i)
  have values (z) := (target.pow 2).hasFieldCoords (F z)
  have nonzero (z) : ∃ j, readings z j ≠ 0 := (values z).exists_ne_zero
  obtain ⟨D, _, lin, coord⟩ := exists_system_of_readings u alg readings nonzero
    (fun j ↦ full ((pulled.pow 2).mem_thetaSpace j))
  have sep := isSeparatingFamily_atGeneric_of_surjective u.surjective
  simp only [atGeneric_eq] at sep coord values
  obtain ⟨h, agree, _⟩ := sep.exists_map_of_coords (p := fun z ↦ v.expMap (F z)) lin
    (emb'.pow (m := 2) (by decide)) coord values
  refine ⟨h, isAdditive_of_universal ?_, agree⟩
  have : Smooth (MonoidalCategoryStruct.tensorObj A A).hom := by rw [tensorObj_hom]; infer_instance
  apply (isSeparatingFamily_atGeneric_of_surjective
    (homEquivToProd.symm.surjective.comp (u.surjective.prodMap u.surjective))).hom_ext
  intro z
  let x := lift (u.expMap z.1) (u.expMap z.2)
  change x ≫ (fst A A + snd A A) ≫ h = x ≫ (fst A A ≫ h + snd A A ≫ h)
  dsimp only [x]
  simp only [← Category.assoc, comp_add, lift_fst, lift_snd]
  rw [← map_add, agree, F.map_add, map_add, agree, agree]


/-- The algebraic map of a diagonal lift agrees on all complex points with
the given order-linear map. Density gives linearity on the schemes. -/
private theorem algebraize_diagonal {O J I I' : Type} [Ring O] [Fintype J] [Finite I] [Finite I']
    {A B : Over (Spec (.of ℂ))} [IsAbelianScheme A] [IsAbelianScheme B] [ModuleObj O A] [ModuleObj O B]
    (u : Uniformisation A (J → ℂ)) (v : Uniformisation B (J → ℂ))
    {L : LineBundle A.left I} (emb : L.IsProjEmbedding A.hom) (par : L.picClass.ParallelogramLaw)
    {N : LineBundle B.left I'} (emb' : N.IsProjEmbedding B.hom) (par' : N.picClass.ParallelogramLaw)
    (f : ComplexPoint A →ₗ[O] ComplexPoint B) (c : J → ℂ) (nonzero : ∀ i, c i ≠ 0)
    (lift : ∀ z, f (u.expMap z) = v.expMap (fun i ↦ c i * z i)) :
    ∃ h : A ⟶ B, IsLinear (R := O) h ∧ ∀ x : ComplexPoint A, x ≫ h = f x := by
  let F : (J → ℂ) →L[ℂ] (J → ℂ) := ContinuousLinearMap.pi fun i ↦ c i • ContinuousLinearMap.proj i
  have inj : Function.Injective F := fun x y eqn ↦ funext fun i ↦ mul_left_cancel₀ (nonzero i) (congrFun eqn i)
  obtain ⟨h, add, hh⟩ := exists_hom_of_period_map u v emb par emb' par' F inj (fun z hz ↦ by
    rw [v.eq_zero_iff, show v.expMap (F z) = f (u.expMap z) from (lift z).symm, (u.eq_zero_iff _).mp hz, map_zero])
  have eqn (x : ComplexPoint A) : x ≫ h = f x := by
    obtain ⟨z,rfl⟩ := u.surjective x
    exact (hh z).trans (lift z).symm
  have sep := isSeparatingFamily_atGeneric_of_surjective u.surjective
  rw [atGeneric_eq] at sep
  refine ⟨h, ⟨fun a ↦ sep.hom_ext fun z ↦ ?_⟩, eqn⟩
  rw [← Category.assoc, ModuleObj.comp_smul, Category.comp_id, eqn, map_smul, ModuleObj.comp_smul, eqn]

/-- Diagonal point maps with opposite composite equal to positive integer multiplication
algebraize to finite étale isogenies. Their kernels on complex points agree with
the original maps. -/
theorem algebraic_isogenies_of_diagonal_lifts {O J I I' : Type} [Ring O] [Fintype J] [Finite I] [Finite I']
    {A B : Over (Spec (.of ℂ))} [IsAbelianScheme A] [IsAbelianScheme B] [ModuleObj O A] [ModuleObj O B]
    (u : Uniformisation A (J → ℂ)) (v : Uniformisation B (J → ℂ))
    {L : LineBundle A.left I} (emb : L.IsProjEmbedding A.hom) (par : L.picClass.ParallelogramLaw)
    {N : LineBundle B.left I'} (emb' : N.IsProjEmbedding B.hom) (par' : N.picClass.ParallelogramLaw)
    (f : ComplexPoint A →ₗ[O] ComplexPoint B) (g : ComplexPoint B →ₗ[O] ComplexPoint A)
    (c d : J → ℂ) (m : ℕ) (hm : 0 < m) (prod : ∀ i, c i * d i = m)
    (forward : ∀ z, f (u.expMap z) = v.expMap (fun i ↦ c i * z i))
    (backward : ∀ z, g (v.expMap z) = u.expMap (fun i ↦ d i * z i))
    (gf : ∀ x, g (f x) = m • x) (fg : ∀ y, f (g y) = m • y) :
    ∃ (q : A ⟶ B) (r : B ⟶ A), IsLinear (R := O) q ∧ IsLinear (R := O) r ∧
      IsIsogeny q ∧ Etale q.left ∧ IsIsogeny r ∧ Etale r.left ∧
      q ≫ r = m • 𝟙 A ∧ r ≫ q = m • 𝟙 B ∧
      (∀ x : ComplexPoint A, x ≫ q = f x) ∧ ∀ y : ComplexPoint B, y ≫ r = g y := by
  have nz (i) := (prod i).trans_ne (Nat.cast_ne_zero.mpr hm.ne')
  obtain ⟨q, lq, hq⟩ := algebraize_diagonal u v emb par emb' par' f c (fun i ↦ left_ne_zero_of_mul (nz i)) forward
  obtain ⟨r, lr, hr⟩ := algebraize_diagonal v u emb' par' emb par g d (fun i ↦ right_ne_zero_of_mul (nz i)) backward
  have comp {X Y : Over (Spec (.of ℂ))} [IsAbelianScheme X] [IsAbelianScheme Y] [ModuleObj O X] [ModuleObj O Y]
      (w : Uniformisation X (J → ℂ)) (a : X ⟶ Y) (b : Y ⟶ X)
      (F : ComplexPoint X →ₗ[O] ComplexPoint Y) (G : ComplexPoint Y →ₗ[O] ComplexPoint X)
      (ha : ∀ x : ComplexPoint X, x ≫ a = F x) (hb : ∀ x : ComplexPoint Y, x ≫ b = G x)
      (eqn : ∀ x, G (F x) = m • x) : a ≫ b = m • 𝟙 X := by
    have sep := isSeparatingFamily_atGeneric_of_surjective w.surjective
    rw [atGeneric_eq] at sep
    exact sep.hom_ext fun z ↦ by rw [← Category.assoc, hb, ha, eqn, comp_nsmul, Category.comp_id]
  have qr := comp u q r f g hq hr gf
  have rq := comp v r q g f hr hq fg
  exact ⟨q,r,lq,lr,(finiteEtale_of_isogeny_pair q r hm qr rq).1,(finiteEtale_of_isogeny_pair q r hm qr rq).2,(finiteEtale_of_isogeny_pair r q hm rq qr).1,(finiteEtale_of_isogeny_pair r q hm rq qr).2,qr,rq,hq,hr⟩

end ERH.VacuumDescent.CubicalFibreModel
