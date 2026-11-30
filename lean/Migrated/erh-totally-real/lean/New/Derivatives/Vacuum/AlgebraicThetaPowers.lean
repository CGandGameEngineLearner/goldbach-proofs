import New.Derivatives.Vacuum.ThetaTranslationDescent
import New.Derivatives.Vacuum.TraceOneThetaLine

/-!
# Algebraic presentations of a prescribed positive theta type

On a uniformised projective abelian variety, a sufficiently positive auxiliary theta
type can absorb any prescribed type. Sections in the auxiliary type give the products
of the two coordinate families. Their projective map factors through the Segre variety.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.ThetaTori New.Variety
open New.PointFn
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A] {V : Type} [FinComplexSpace V]
  (u : Uniformisation A V)

local notation "e" => atGeneric (O := ℂ) u.expMap

/-- A family of sections generates on all field-valued points as soon as it
generates on the marked exponential. Its common zero set on each chart is closed. -/
private theorem generates_of_exp {I J : Type} {M : LineBundle A.left I}
    (s : J → M.H0 ℂ) (gen : ∀ i z, LandsIn (e z) (M.opens i) →
      ∃ j, (s j).val i (.of ℂ) (e z) ≠ 0)
    (i : I) (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ A.left)
    (ht : LandsIn t (M.opens i)) : ∃ j, (s j).val i (.of K) t ≠ 0 := by
  classical
  choose r hr using fun j ↦ ((s j).property.1.1 i).exists_ofSection
  let U := ⨆ j, A.left.basicOpen (r j)
  have inside (k : Type) [Field k] {p : Spec (CommRingCat.of k) ⟶ A.left}
      (hp : LandsIn p (M.opens i)) (j : J) :
      p (IsLocalRing.closedPoint k) ∈ A.left.basicOpen (r j) ↔ (s j).val i _ p ≠ 0 := by
    rw [← landsIn_iff_mem, landsIn_basicOpen hp, hr j _ p hp, isUnit_iff_ne_zero]
  by_contra! bad
  let S : Set A.left := (M.opens i : Set A.left) ∩ (U : Set A.left)ᶜ
  have ne : S.Nonempty := by
    refine ⟨t (IsLocalRing.closedPoint K), landsIn_iff_mem.mp ht, ?_⟩
    intro h
    obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    exact (inside K ht j).mp hj (bad j)
  obtain ⟨x,hx⟩ := exists_point_mem A ((M.opens i).isOpen.isLocallyClosed.inter
    U.isOpen.isClosed_compl.isLocallyClosed) ne
  obtain ⟨z,rfl⟩ := u.surjective x
  have base : e z = (u.expMap z).left := congrFun (atGeneric_eq _) z
  have pt : (IsLocalRing.closedPoint ℂ) = (default : Spec (CommRingCat.of ℂ)) := Subsingleton.elim _ _
  have hi : LandsIn (e z) (M.opens i) := landsIn_iff_mem.mpr (by rw [base, pt]; exact hx.1)
  obtain ⟨j,hj⟩ := gen i z hi
  exact hx.2 (TopologicalSpace.Opens.mem_iSup.mpr ⟨j, by simpa only [base, pt] using (inside ℂ hi j).mpr hj⟩)

/-- A basepoint-free finite family in the image of theta evaluation defines
the corresponding algebraic projective map, with precisely those coordinates. -/
theorem exists_system_of_readings {I J : Type} [Finite J]
    {M : LineBundle A.left I} {B : RealComplexForm V} {χ : V → ℂ} {a : V → I → ℂ}
    (h : HasThetaCoords u.lattice e M B χ a) (f : V → J → ℂ)
    (nz : ∀ z, ∃ j, f z j ≠ 0) (alg : ∀ j, (fun z ↦ f z j) ∈ (thetaEval h).range) :
    ∃ L : LineBundle A.left J, L.picClass = M.picClass ∧ L.IsLinearSystem ∧
      ∀ z, L.IsHomogeneousCoords (e z) (f z) := by
  choose s hs using alg
  have read (z i j) (hi : LandsIn (e z) (M.opens i)) :=
    (thetaEval_eq_iff h (s j) _).mp (hs j) i z (((h.hasFieldCoords z i).1).mp hi).ne_zero
  have gen := generates_of_exp u s (by
    intro i z hi
    obtain ⟨j,hj⟩ := nz z
    exact ⟨j, (read z i j hi).trans_ne (div_ne_zero hj (((h.hasFieldCoords z i).1).mp hi).ne_zero)⟩)
  obtain ⟨p, cls, hc⟩ := M.exists_picClass_eq_pull_hyperplane (𝟙 _)
    (fun j ↦ (s j).property.1) (fun i K _ t ht ↦ by simpa using gen i K t (by simpa using ht))
  refine ⟨_, cls.symm, ProjSpace.isLinearSystem_hyperplaneBundle.pull p, fun z ↦ ?_⟩
  obtain ⟨i,hi⟩ := M.exists_landsIn (e z)
  have ha := ((h.hasFieldCoords z i).1).mp hi
  have coords := (hc i _ _ hi).smul ha
  convert coords using 1
  ext j
  change f z j = a z i * (s j).val i _ (e z)
  rw [read z i j hi]
  field_simp [ha.ne_zero]

/-- The first projective factor of a pure tensor of two basepoint-free
coordinate families is algebraic when the product is algebraic. -/
private theorem exists_factor_system {I J : Type} [Finite I] [Finite J]
    (f : V → I → ℂ) (g : V → J → ℂ) (hf : ∀ z, ∃ i, f z i ≠ 0) (hg : ∀ z, ∃ j, g z j ≠ 0)
    {M : LineBundle A.left (I × J)} (lin : M.IsLinearSystem)
    (prod : ∀ z, M.IsHomogeneousCoords (e z) (fun ij ↦ f z ij.1 * g z ij.2)) :
    ∃ L : LineBundle A.left I, L.IsLinearSystem ∧ ∀ z, L.IsHomogeneousCoords (e z) (f z) := by
  let S := Spec (CommRingCat.of ℂ)
  let Z := Limits.prod (ProjSpace J) S
  let X := Limits.prod (ProjSpace I) Z
  let q : X ⟶ Z := Limits.prod.snd
  let r : Z ⟶ S := Limits.prod.snd
  let N := (ProjSpace.hyperplaneBundle I).pull (Limits.prod.fst : X ⟶ ProjSpace I)
  let D := (ProjSpace.hyperplaneBundle J).pull (Limits.prod.fst : Z ⟶ ProjSpace J)
  have en : N.IsProjEmbedding q := isProjEmbedding_projSpace
  have ed : D.IsProjEmbedding r := isProjEmbedding_projSpace
  let T : Over S := Over.mk (q ≫ r)
  choose y hy hyc using fun z ↦ ProjSpace.exists_isHomogeneousCoords
    (𝟙 S) (isUnit_iff_ne_zero.mpr (hg z).choose_spec)
  choose x hx hxc using fun z ↦ ProjSpace.exists_isHomogeneousCoords
    (y z) (isUnit_iff_ne_zero.mpr (hf z).choose_spec)
  let pt (z : V) : ComplexPoint T := Over.homMk (x z) (by
    change x z ≫ Limits.prod.snd ≫ Limits.prod.snd = 𝟙 S
    rw [← Category.assoc, hx z, hy z])
  have hc (z) : (N.mul (D.pull q)).IsHomogeneousCoords (pt z).left
      (fun ij ↦ f z ij.1 * g z ij.2) := by
    apply (hxc z).mul
    exact LineBundle.IsHomogeneousCoords.pull_iff.mpr (by rw [show x z ≫ q = y z from hx z]; exact hyc z)
  have sep := isSeparatingFamily_atGeneric_of_surjective u.surjective
  rw [atGeneric_eq] at sep
  simp only [atGeneric_eq] at prod ⊢
  obtain ⟨d, hd, _⟩ := sep.exists_map_of_coords (p := pt) lin (en.mul ed) prod hc
  refine ⟨N.pull d.left, en.isLinearSystem.pull _, fun z ↦ ?_⟩
  apply LineBundle.IsHomogeneousCoords.pull_iff.mpr
  change N.IsHomogeneousCoords ((u.expMap z ≫ d).left) _
  rw [hd z]
  exact hxc z

/-- A finite basis of theta functions of each degree at least two has no
common zero. Keeping its span will give every algebraic reading in that degree. -/
private theorem exists_generating_family {B : RealComplexForm V} {χ : V → ℂ}
    (h : IsAppellHumbert (L := u.lattice) B χ) [IsPosRiemann B] (n : ℕ) (hn : 1 < n) :
    ∃ (I : Type) (_ : Fintype I) (a : V → I → ℂ),
      (∀ i, (fun z ↦ a z i) ∈ RealComplexForm.thetaSpace (L := u.lattice) (χ ^ n) (n • B)) ∧
      (∀ z, ∃ i, a z i ≠ 0) ∧
      Submodule.span ℂ (Set.range fun i z ↦ a z i) =
        RealComplexForm.thetaSpace (L := u.lattice) (χ ^ n) (n • B) := by
  let T := RealComplexForm.thetaSpace (L := u.lattice) (χ ^ n) (n • B)
  have : IsPosRiemann (n • B) := IsPosRiemann.nsmul inferInstance (by omega)
  have : Module.Finite ℂ T := (h.nsmul n).finite_thetaSpace
  let b := Module.finBasis ℂ T
  refine ⟨_, inferInstance, fun z i ↦ (b i).val z, fun i ↦ (b i).property, ?_, ?_⟩
  · intro z
    obtain ⟨f, hf, nz⟩ := h.exists_mem_thetaSpace_nsmul_apply_ne_zero z n hn
    by_contra! bad
    let p : T := ⟨f,hf⟩
    have eqn := congrArg (fun t : T ↦ t.val z) (b.sum_repr p)
    apply nz
    change (∑ i, (b.repr p i) • b i).val z = f z at eqn
    rw [Submodule.coe_sum, Finset.sum_apply] at eqn
    simpa only [SetLike.val_smul, Pi.smul_apply, bad, smul_zero, Finset.sum_const_zero] using eqn.symm
  · change Submodule.span ℂ (Set.range (T.subtype ∘ b)) = T
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- Two linear systems with the same homogeneous coordinates on the exponential
give the same morphism to projective space, hence the same Picard class. -/
private theorem eq_of_coords_on_exp {I : Type} [Finite I] {M N : LineBundle A.left I}
    (hM : M.IsLinearSystem) (hN : N.IsLinearSystem) {f : V → I → ℂ}
    (mc : ∀ z, M.IsHomogeneousCoords (e z) (f z))
    (nc : ∀ z, N.IsHomogeneousCoords (e z) (f z)) : M = N := by
  let S := Spec (CommRingCat.of ℂ)
  let G : Over S := Over.mk (Limits.prod.snd : Limits.prod (ProjSpace I) S ⟶ S)
  obtain ⟨m, hm, mm⟩ := hM.exists_hom_projSpace A.hom
  obtain ⟨n, hn, nn⟩ := hN.exists_hom_projSpace A.hom
  let p : A ⟶ G := Over.homMk m hm
  let q : A ⟶ G := Over.homMk n hn
  let H := (ProjSpace.hyperplaneBundle I).pull (Limits.prod.fst : G.left ⟶ ProjSpace I)
  have emb : H.IsProjEmbedding G.hom := isProjEmbedding_projSpace
  have sep := isSeparatingFamily_atGeneric_of_surjective u.surjective
  rw [atGeneric_eq] at sep
  have step (z : V) : u.expMap z ≫ p = u.expMap z ≫ q := by
    apply Over.OverMorphism.ext
    apply emb.eq_of_isHomogeneousCoords (show (u.expMap z ≫ p).left ≫ G.hom = (u.expMap z ≫ q).left ≫ G.hom by simp)
    · exact LineBundle.IsHomogeneousCoords.pull_iff.mp (mm ▸ mc z)
    · exact LineBundle.IsHomogeneousCoords.pull_iff.mp (nn ▸ nc z)
    · exact H.exists_landsIn _
  have : IsProper G.hom := emb.isProper
  have same : m = n := congrArg CommaMorphism.left (sep.hom_ext step)
  exact mm.symm.trans (same ▸ nn)

/-- A generated family of sections of a complete theta system defines a
bundle in that system's class, regardless of its chart indices. -/
theorem class_eq_of_complete {I J : Type} [Finite J] {M : LineBundle A.left I}
    {N : LineBundle A.left J} {B : RealComplexForm V} {χ : V → ℂ} {a : V → I → ℂ}
    (c : HasThetaCoords u.lattice e M B χ a)
    (complete : RealComplexForm.thetaSpace (L := u.lattice) χ B ≤ (thetaEval c).range)
    (lin : N.IsLinearSystem) {f : V → J → ℂ} (coords : ∀ z, N.IsHomogeneousCoords (e z) (f z))
    (mem : ∀ j, (fun z ↦ f z j) ∈ RealComplexForm.thetaSpace (L := u.lattice) χ B) :
    N.picClass = M.picClass := by
  obtain ⟨L, cls, gen, lc⟩ := exists_system_of_readings u c f
    (fun z ↦ (coords z).exists_ne_zero) (fun j ↦ complete (mem j))
  exact (eq_of_coords_on_exp u lin gen coords lc) ▸ cls

/-- The complete system of an even multiplier is symmetric under inversion.
Its reflected coordinates are again theta functions of precisely the same type. -/
private theorem pull_neg_of_complete {I : Type} [Finite I] {L : LineBundle A.left I}
    {B : RealComplexForm V} {χ : V → ℂ} {a : V → I → ℂ}
    (c : HasThetaCoords u.lattice e L B χ a)
    (complete : RealComplexForm.thetaSpace (L := u.lattice) χ B ≤ (thetaEval c).range)
    (even : ∀ l ∈ u.lattice, χ (-l) = χ l) : (L.pull (-𝟙 A).left).picClass = L.picClass := by
  have eqn (z) : e z ≫ (-𝟙 A).left = e (-z) := by
    change (u.expMap z ≫ (-𝟙 A)).left = (u.expMap (-z)).left
    rw [AddGrpObj.comp_neg, Category.comp_id, map_neg]
  apply class_eq_of_complete u c complete (c.isLinearSystem.pull (-𝟙 A).left) (f := fun z i ↦ a (-z) i)
    (fun z ↦ LineBundle.IsHomogeneousCoords.pull_iff.mpr ((eqn z).symm ▸ c.hasFieldCoords (-z)))
  intro i
  refine ⟨(c.mem_thetaSpace i).1.comp (differentiable_id.neg), fun l hl z ↦ ?_⟩
  simpa [neg_add, add_comm (-z) (-l), even l hl] using (c.mem_thetaSpace i).2 (-l) (u.lattice.neg_mem hl) (-z)

/-- On the given algebraic torus, every positive Appell–Humbert type has a
complete algebraic system in degree n ≥ 2. The auxiliary projective system
can have any polarization. -/
theorem exists_algebraic_theta_power {J : Type} {N : LineBundle A.left J}
    {B H : RealComplexForm V} {χ ψ : V → ℂ} {a : V → J → ℂ}
    (aux : HasThetaCoords u.lattice e N B χ a) [IsPosRiemann B] (par : N.picClass.ParallelogramLaw)
    (target : IsAppellHumbert (L := u.lattice) H ψ) [IsPosRiemann H] (n : ℕ) (hn : 1 < n) :
    ∃ (I : Type) (_ : Fintype I) (L : LineBundle A.left I) (f : V → I → ℂ)
      (c : HasThetaCoords u.lattice e L (n • H) (ψ ^ n) f),
      RealComplexForm.thetaSpace (L := u.lattice) (ψ ^ n) (n • H) ≤ (thetaEval c).range := by
  classical
  have pos : ∀ᶠ m : ℕ in Filter.atTop, IsPosRiemann (B + -((m : ℝ)⁻¹ • H)) :=
    tendsto_inv_atTop_nhds_zero_nat.zero_smul_const H (IsPosRiemann.eventually_add_neg (L := u.lattice) (B := B))
  obtain ⟨m, hm, hm0⟩ := (pos.and (Filter.eventually_ne_atTop 0)).exists
  let C := m • B + -H
  let ξ := χ ^ m * ψ⁻¹
  have : IsPosRiemann C := by simpa [C, ← smul_assoc, hm0] using hm.nsmul hm0
  have hC : IsAppellHumbert (L := u.lattice) C ξ := (aux.isAppellHumbert.nsmul m).add target.neg
  obtain ⟨I, fi, f, hf, nf, span⟩ := exists_generating_family u target n hn
  obtain ⟨K, fk, g, hg, ng, _⟩ := exists_generating_family u hC n hn
  let d := n * m
  have hd : d ≠ 0 := Nat.mul_ne_zero (by omega) hm0
  have : IsPosRiemann (d • B) := IsPosRiemann.nsmul inferInstance hd
  have par' : (N.pow d).picClass.ParallelogramLaw := by
    intro T x y
    have heq := congrArg (d • ·) (par x y)
    simpa [LineBundle.picClass_pow, Pic.atPoint, smul_add, smul_comm d (2 : ℕ)] using heq
  have ran := thetaSpace_le_range_of_parallelogram u (aux.pow d) par'
  have alg (ij : I × K) : (fun z ↦ f z ij.1 * g z ij.2) ∈ (thetaEval (aux.pow d)).range := by
    apply ran
    have law := thetaSpace.mul (hf ij.1) (hg ij.2)
    have forms : n • H + n • C = d • B := by
      unfold C d
      rw [smul_add, smul_neg, mul_smul]
      abel
    rw [forms] at law
    refine ⟨law.1, fun l hl z ↦ ?_⟩
    have eqn := law.2 l hl z
    change f (z+l) ij.1 * g (z+l) ij.2 = _ at eqn ⊢
    rw [eqn]
    have mult : (ψ ^ n * ξ ^ n) l = (χ ^ d) l := by
      change ψ l ^ n * (χ l ^ m * (ψ l)⁻¹) ^ n = χ l ^ (n * m)
      rw [Nat.mul_comm n m, pow_mul, mul_pow, inv_pow]
      field_simp [target.ne_zero hl]
    rw [mult]
    rfl
  obtain ⟨M, _, lin, prod⟩ := exists_system_of_readings u (aux.pow d) (fun z (ij : I × K) ↦ f z ij.1 * g z ij.2)
    (fun z ↦ ⟨⟨(nf z).choose, (ng z).choose⟩, mul_ne_zero (nf z).choose_spec (ng z).choose_spec⟩) alg
  obtain ⟨L, linL, coords⟩ := exists_factor_system u f g nf ng lin prod
  let c : HasThetaCoords u.lattice e L (n • H) (ψ ^ n) f := ⟨linL, target.nsmul n, hf, coords⟩
  refine ⟨I, fi, L, f, c, ?_⟩
  rw [← span, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact ⟨coordSection linL i, thetaEval_coordSection c i⟩

section CompareTori

open CartesianMonoidalCategory Over

variable {A' : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A']
  (v : Uniformisation A' V) {I J : Type} [Finite I] [Finite J]
  {N : LineBundle A.left I} {M : LineBundle A'.left J}

/-- A positive algebraic theta system on the source suffices to realize a period
map into a projective target. Its tensor product with the pulled-back target
system is positive even when the map on the covers has a kernel. -/
theorem existsUnique_hom_of_thetaSystem {W : Type} [FinComplexSpace W]
    (v : Uniformisation A' W) (F : V →L[ℂ] W) (period : ∀ l ∈ u.lattice, F l ∈ v.lattice)
    {B : RealComplexForm V} {χ : V → ℂ} {a : V → I → ℂ}
    (aux : HasThetaCoords u.lattice e N B χ a) [pos : IsPosRiemann B] (par : N.picClass.ParallelogramLaw)
    (emb' : M.IsProjEmbedding A'.hom) (par' : M.picClass.ParallelogramLaw) :
    ∃! f : A ⟶ A', IsAdditive f ∧ ∀ z, u.expMap z ≫ f = v.expMap (F z) := by
  obtain ⟨C, ψ, b, target, pos'⟩ := v.appell_humbert emb' par'
  let t := fun z : V ↦ atGeneric (O := ℂ) v.expMap (F z)
  have pull := target.pull (e' := t) (f := 𝟙 A'.left) F (fun _ ↦ (Category.comp_id _).symm) period
  have positive : IsPosRiemann (C.pullForm F + B) := by
    constructor
    intro x hx
    simp only [map_add, LinearMap.add_apply, riemannForm_pullForm, map_smul]
    apply add_pos_of_nonneg_of_pos _ (pos.riemannForm_pos x hx)
    by_cases hz : F x = 0
    · simp [hz]
    · exact (pos'.riemannForm_pos _ hz).le
  obtain ⟨K, _, L, θ, coords, complete⟩ :=
    exists_algebraic_theta_power u aux par (pull.isAppellHumbert.add aux.isAppellHumbert) 2 (by decide)
  let g (z : V) (j : Fin 2 → J) := ∏ i, b (F z) (j i)
  let h (z : V) (j : Fin 2 → I) := ∏ i, a z (j i)
  have ng (z : V) : ∃ j, g z j ≠ 0 := ((target.pow 2).hasFieldCoords (F z)).exists_ne_zero
  have nh (z : V) : ∃ j, h z j ≠ 0 := ((aux.pow 2).hasFieldCoords z).exists_ne_zero
  obtain ⟨D, _, system, read⟩ := exists_system_of_readings u coords
    (fun z (ij : (Fin 2 → J) × (Fin 2 → I)) ↦ g z ij.1 * h z ij.2)
    (fun z ↦ ⟨((ng z).choose, (nh z).choose), mul_ne_zero (ng z).choose_spec (nh z).choose_spec⟩)
    (fun ij ↦ complete (by
      rw [smul_add, mul_pow]
      exact thetaSpace.mul ((pull.pow 2).mem_thetaSpace ij.1) ((aux.pow 2).mem_thetaSpace ij.2)))
  obtain ⟨S, lin, hc⟩ := exists_factor_system u g h ng nh system read
  have sep := isSeparatingFamily_atGeneric_of_surjective u.surjective
  rw [atGeneric_eq] at sep
  obtain ⟨f, mark, _⟩ := sep.exists_map_of_coords (p := fun z ↦ v.expMap (F z)) lin (emb'.pow two_ne_zero)
    (fun z ↦ by simpa only [atGeneric_eq] using hc z)
    (fun z ↦ by simpa only [atGeneric_eq] using (target.pow 2).hasFieldCoords (F z))
  refine ⟨f, ⟨isAdditive_of_universal ?_, mark⟩, fun g hg ↦ sep.hom_ext (fun z ↦ (hg.2 z).trans (mark z).symm)⟩
  have : Smooth (MonoidalCategoryStruct.tensorObj A A).hom := by
    rw [tensorObj_hom]
    infer_instance
  apply (isSeparatingFamily_atGeneric_of_surjective
    (homEquivToProd.symm.surjective.comp (u.surjective.prodMap u.surjective))).hom_ext
  rintro ⟨x, y⟩
  change lift (u.expMap x) (u.expMap y) ≫ _ = lift (u.expMap x) (u.expMap y) ≫ _
  simp only [← Category.assoc, comp_add, lift_fst, lift_snd]
  rw [← map_add, mark, map_add, map_add, mark, mark]

/-- A complex linear map taking periods to periods induces a unique algebraic
homomorphism between projectively uniformised abelian varieties. Tensoring
the pulled-back target coordinates with those of the source gives a positive
form even when the linear map has a kernel. -/
theorem existsUnique_hom_of_periodMap {W : Type} [FinComplexSpace W]
    (v : Uniformisation A' W) (F : V →L[ℂ] W) (period : ∀ l ∈ u.lattice, F l ∈ v.lattice)
    (emb : N.IsProjEmbedding A.hom) (par : N.picClass.ParallelogramLaw)
    (emb' : M.IsProjEmbedding A'.hom) (par' : M.picClass.ParallelogramLaw) :
    ∃! f : A ⟶ A', IsAdditive f ∧ ∀ z, u.expMap z ≫ f = v.expMap (F z) := by
  obtain ⟨B, χ, a, aux, pos⟩ := u.appell_humbert emb par
  exact existsUnique_hom_of_thetaSystem u v F period aux par emb' par'

/-- For nested full period lattices the induced map is an isogeny. Its kernel
on complex points has exactly the relative index of the source lattice. -/
theorem exists_isogeny_of_period_inclusion (incl : u.lattice ≤ v.lattice)
    (emb : N.IsProjEmbedding A.hom) (par : N.picClass.ParallelogramLaw)
    (emb' : M.IsProjEmbedding A'.hom) (par' : M.picClass.ParallelogramLaw) :
    ∃ f : A ⟶ A', IsIsogeny f ∧ (∀ z, u.expMap z ≫ f = v.expMap z) ∧
      Nat.card {y : ComplexPoint A // y ≫ f = 0} = u.lattice.toAddSubgroup.relIndex v.lattice.toAddSubgroup := by
  obtain ⟨f, ⟨add, mark⟩, _⟩ := existsUnique_hom_of_periodMap u v (ContinuousLinearMap.id ℂ V)
    (fun _ hl ↦ incl hl) emb par emb' par'
  change ∀ z, u.expMap z ≫ f = v.expMap z at mark
  let points : ComplexPoint A →+ ComplexPoint A' :=
    AddMonoidHom.mk' (fun x ↦ x ≫ f) (fun x y ↦ add_comp x y f)
  let K := points.ker
  let t : v.lattice →+ K :=
    { toFun x := ⟨u.expMap x, (mark x).trans ((v.eq_zero_iff x).mp x.property)⟩
      map_zero' := Subtype.ext (map_zero u.expMap)
      map_add' := fun x y ↦ Subtype.ext (map_add u.expMap x.val y.val) }
  have onto : Function.Surjective t := by
    rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := u.surjective y
    exact ⟨⟨z, (v.eq_zero_iff z).mpr ((mark z).symm.trans hy)⟩, rfl⟩
  have ker : t.ker = (u.lattice.submoduleOf v.lattice).toAddSubgroup := by
    ext x
    change (t x = 0) ↔ (x.val ∈ u.lattice)
    rw [u.eq_zero_iff, Subtype.ext_iff]
    rfl
  have finite : Finite (v.lattice ⧸ (u.lattice.submoduleOf v.lattice).toAddSubgroup) := by
    refine (Submodule.finiteQuotient_iff _).mpr ?_
    simp [ZLattice.rank ℝ, (Submodule.submoduleOfEquivOfLe incl).finrank_eq]
  let equivalence := QuotientAddGroup.quotientKerEquivOfSurjective t onto
  have card : Nat.card K = u.lattice.toAddSubgroup.relIndex v.lattice.toAddSubgroup := by
    change Nat.card K = Nat.card (v.lattice ⧸ (u.lattice.submoduleOf v.lattice).toAddSubgroup)
    exact (Nat.card_congr equivalence.symm.toEquiv).trans (by rw [ker])
  have : Finite (v.lattice ⧸ t.ker) := ker ▸ finite
  have : Finite {y : ComplexPoint A // y ≫ f = 0} := Finite.of_surjective _ equivalence.surjective
  refine ⟨f, isIsogeny_of_finite_complexKernel f ?_, mark, card⟩
  intro y
  obtain ⟨z, rfl⟩ := v.surjective y
  exact ⟨u.expMap z, mark z⟩

/-- A positive theta system with the marked periods already identifies the source
with the projective target. The algebraic map is bijective on complex points
by the two kernel formulas, and its finite kernel is reduced in characteristic zero. -/
theorem existsUnique_iso_of_thetaSystem (lat : u.lattice = v.lattice)
    {B : RealComplexForm V} {χ : V → ℂ} {a : V → I → ℂ}
    (aux : HasThetaCoords u.lattice e N B χ a) [IsPosRiemann B] (par : N.picClass.ParallelogramLaw)
    (emb' : M.IsProjEmbedding A'.hom) (par' : M.picClass.ParallelogramLaw) :
    ∃! i : A ≅ A', IsAdditive i.hom ∧ ∀ z, u.expMap z ≫ i.hom = v.expMap z := by
  obtain ⟨f, ⟨add, mark⟩, uniq⟩ := existsUnique_hom_of_thetaSystem u v (ContinuousLinearMap.id ℂ V)
    (fun _ hl ↦ lat.le hl) aux par emb' par'
  change ∀ z, u.expMap z ≫ f = v.expMap z at mark
  have bij : Function.Bijective (fun y : ComplexPoint A ↦ y ≫ f) := by
    constructor
    · intro x y eqn
      obtain ⟨a, rfl⟩ := u.surjective x
      obtain ⟨b, rfl⟩ := u.surjective y
      change u.expMap a ≫ f = u.expMap b ≫ f at eqn
      rw [mark, mark, ← sub_eq_zero, ← map_sub, ← v.eq_zero_iff, ← lat, u.eq_zero_iff, map_sub, sub_eq_zero] at eqn
      exact eqn
    · intro y
      obtain ⟨z, rfl⟩ := v.surjective y
      exact ⟨u.expMap z, mark z⟩
  have := isIso_of_bijective_complexPoints f bij
  exact ⟨asIso f, ⟨add, mark⟩, fun j hj ↦ Iso.ext (uniq j.hom hj)⟩

/-- Two independently polarized projective abelian varieties with the same
marked periods are uniquely isomorphic compatibly with their exponentials. -/
theorem existsUnique_iso_of_lattice_eq (lat : u.lattice = v.lattice)
    (emb : N.IsProjEmbedding A.hom) (par : N.picClass.ParallelogramLaw)
    (emb' : M.IsProjEmbedding A'.hom) (par' : M.picClass.ParallelogramLaw) :
    ∃! i : A ≅ A', IsAdditive i.hom ∧ ∀ z, u.expMap z ≫ i.hom = v.expMap z := by
  obtain ⟨B, χ, a, aux, pos⟩ := u.appell_humbert emb par
  exact existsUnique_iso_of_thetaSystem u v lat aux par emb' par'

end CompareTori

open ERH.VacuumDescent.AppellHumbertLine
open Complex

/-- A translation preserving the difference of the cubic and quadratic
systems pairs integrally with every period of the prescribed form. -/
private theorem mem_dual_of_translation {I K : Type} {U : LineBundle A.left I} {D : LineBundle A.left K}
    {H : RealComplexForm V} {ψ : V → ℂ} {a : V → I → ℂ} {b : V → K → ℂ}
    (target : IsAppellHumbert (L := u.lattice) H ψ)
    (up : HasThetaCoords u.lattice e U (3 • H) (ψ ^ 3) a)
    (lo : HasThetaCoords u.lattice e D (2 • H) (ψ ^ 2) b) (v : V)
    (eqn : ((U.mul D.inv).pull (translation (u.expMap v)).left).picClass = (U.mul D.inv).picClass) :
    v ∈ RealComplexForm.dualLattice (L := u.lattice) H := by
  let t := (translation (u.expMap v)).left
  have eq' : ((U.pull t).mul D).picClass = (U.mul (D.pull t)).picClass := by
    change (U.pull t).picClass + -(D.pull t).picClass = U.picClass + -D.picClass at eqn
    change (U.pull t).picClass + D.picClass = U.picClass + (D.pull t).picClass
    linear_combination (norm := module) eqn
  obtain ⟨w, hw⟩ := LineBundle.picClass_eq_iff.mp eq'
  have chars := (((up.pull_translate (u.atGeneric_add v)).mul lo).riemannForm_eq_of_isFrame
    (up.mul (lo.pull_translate (u.atGeneric_add v))) hw u.holomorphicAt u.atGeneric_add_of_mem).2.1
  intro l hl
  have ph (n : ℕ) : (n • H).riemannPhase l v = H.riemannPhase l v ^ n := by
    simp only [RealComplexForm.riemannPhase, map_nsmul, LinearMap.smul_apply, AddChar.map_nsmul_eq_pow, Circle.coe_pow]
  have hphase : H.riemannPhase l v = 1 := by
    have eq := chars l hl
    change (ψ l ^ 3 * (3 • H).riemannPhase l v) * ψ l ^ 2 =
      ψ l ^ 3 * (ψ l ^ 2 * (2 • H).riemannPhase l v) at eq
    rw [ph, ph] at eq
    have hχ := target.ne_zero hl
    have hnon : H.riemannPhase l v ≠ 0 := Circle.coe_ne_zero _
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 5 hχ) (pow_ne_zero 2 hnon))
    linear_combination eq
  have integral := fourierChar_eq_one_iff.mp (Circle.coe_eq_one.mp hphase)
  obtain ⟨k,hk⟩ := integral
  exact ⟨-k, by rw [riemannForm_swap, hk, Int.cast_neg]⟩

/-- A presentation of a class as the quotient of a finite cubic and a finite
quadratic algebraic theta system, both of the given Appell–Humbert type. -/
def IsThetaQuotient {I : Type} (L : LineBundle A.left I) (H : RealComplexForm V) (ψ : V → ℂ) : Prop :=
  ∃ (J K : Type) (_ : Fintype J) (_ : Fintype K) (U : LineBundle A.left J) (D : LineBundle A.left K)
    (a : V → J → ℂ) (b : V → K → ℂ),
    Nonempty (HasThetaCoords u.lattice e U (3 • H) (ψ ^ 3) a) ∧
    Nonempty (HasThetaCoords u.lattice e D (2 • H) (ψ ^ 2) b) ∧ L.picClass = U.picClass - D.picClass

/-- The quotient of the complete systems of degree three and two realizes
the *specified* positive type in degree one, with every entire section.
Its characteristic is fixed before the algebraic line is constructed. -/
theorem exists_thetaQuotient_with_readings {J : Type} {N : LineBundle A.left J}
    {B H : RealComplexForm V} {χ ψ : V → ℂ} {a : V → J → ℂ}
    (aux : HasThetaCoords u.lattice e N B χ a) [IsPosRiemann B] (par : N.picClass.ParallelogramLaw)
    (target : IsAppellHumbert (L := u.lattice) H ψ) [IsPosRiemann H] :
    ∃ (I : Type) (_ : Fintype I) (L : LineBundle A.left I) (F : CoverFrame e L),
      IsThetaQuotient u L H ψ ∧
      (∃ (K : Type) (D : LineBundle A.left K) (b : V → K → ℂ), D.picClass = 2 • L.picClass ∧
        Nonempty (HasThetaCoords u.lattice e D (2 • H) (ψ ^ 2) b)) ∧
      (∀ v : V, (L.pull (translation (u.expMap v)).left).picClass = L.picClass →
        v ∈ RealComplexForm.dualLattice (L := u.lattice) H) ∧
      ((∀ l ∈ u.lattice, ψ (-l) = ψ l) → (L.pull (-𝟙 A).left).IsIsomorphic L) ∧
      (∀ l ∈ u.lattice, ∀ z i, F.value (z+l) i = factor H ψ l z * F.value z i) ∧
      ∀ f ∈ RealComplexForm.thetaSpace (L := u.lattice) ψ H,
        ∃ s : L.H0 ℂ, ∀ z i, LandsIn (e z) (L.opens i) → F.value z i * s.val i (.of ℂ) (e z) = f z := by
  obtain ⟨I, _, U, a₃, c₃, ran⟩ := exists_algebraic_theta_power u aux par target 3 (by decide)
  obtain ⟨K, _, D, a₂, c₂, ran₂⟩ := exists_algebraic_theta_power u aux par target 2 (by decide)
  let L := U.mul D.inv
  let F := (CoverFrame.ofThetaCoords c₃).ratio (CoverFrame.ofThetaCoords c₂)
  obtain ⟨_, _, S, _, c₆, ran₆⟩ := exists_algebraic_theta_power u aux par target 6 (by decide)
  have upper : (U.pow 2).picClass = S.picClass :=
    class_eq_of_complete u c₆ ran₆ (c₃.pow 2).isLinearSystem (c₃.pow 2).hasFieldCoords
      (fun i ↦ by simpa only [← pow_mul, ← mul_smul, Nat.reduceMul] using (c₃.pow 2).mem_thetaSpace i)
  have lower : (D.pow 3).picClass = S.picClass :=
    class_eq_of_complete u c₆ ran₆ (c₂.pow 3).isLinearSystem (c₂.pow 3).hasFieldCoords
      (fun i ↦ by simpa only [← pow_mul, ← mul_smul, Nat.reduceMul] using (c₂.pow 3).mem_thetaSpace i)
  have twice : D.picClass = 2 • L.picClass := by
    have equal := lower.trans upper.symm
    rw [LineBundle.picClass_pow, LineBundle.picClass_pow] at equal
    change D.picClass = 2 • (U.picClass + -D.picClass)
    linear_combination (norm := module) equal
  have factorLaw {n : ℕ} {g : V → ℂ}
      (mem : g ∈ RealComplexForm.thetaSpace (L := u.lattice) (ψ ^ n) (n • H))
      {l : V} (hl : l ∈ u.lattice) (z : V) : g (z+l) = factor H ψ l z ^ n * g z := by
    rw [mem.2 l hl z]
    simp [factor, mul_pow, ← exp_nat_mul, mul_add, mul_div_assoc]
  have aut (l) (hl : l ∈ u.lattice) (z) (i : I × K) :
      F.value (z+l) i = factor H ψ l z * F.value z i := by
    change a₃ (z+l) i.1 / a₂ (z+l) i.2 = _ * (a₃ z i.1 / a₂ z i.2)
    rw [factorLaw (c₃.mem_thetaSpace _) hl, factorLaw (c₂.mem_thetaSpace _) hl]
    have nz : factor H ψ l z ≠ 0 := mul_ne_zero (target.ne_zero hl) (exp_ne_zero _)
    simp [div_eq_mul_inv, field]
  have symmetric (even : ∀ l ∈ u.lattice, ψ (-l) = ψ l) : (L.pull (-𝟙 A).left).IsIsomorphic L := by
    have p₃ := pull_neg_of_complete u c₃ ran fun l hl ↦ congrArg (· ^ 3) (even l hl)
    have p₂ := pull_neg_of_complete u c₂ ran₂ fun l hl ↦ congrArg (· ^ 2) (even l hl)
    apply LineBundle.picClass_eq_iff.mp
    change (U.pull (-𝟙 A).left).picClass + -(D.pull (-𝟙 A).left).picClass = U.picClass + -D.picClass
    rw [p₃, p₂]
  refine ⟨I × K, inferInstance, L, F, ⟨I, K, inferInstance, inferInstance, U, D, a₃, a₂, ⟨c₃⟩, ⟨c₂⟩, by rfl⟩,
    ⟨K, D, a₂, twice, ⟨c₂⟩⟩, mem_dual_of_translation u target c₃ c₂, symmetric, aut, fun f hf ↦ ?_⟩
  have cls : (L.mul D).picClass = U.picClass := by
    change U.picClass + -D.picClass + D.picClass = _
    abel
  obtain ⟨s,hs⟩ := exists_section_of_generated_twist u c₂.isLinearSystem c₃ ran cls
    (fun z i ↦ f z / F.value z i)
    (fun z i hi ↦ (analyticAt_of_eventually_differentiableAt (.of_forall hf.1)).div
      (F.analytic z i hi) (F.nonzero z i hi)) (by
      intro z i j hi hj
      field_simp [F.nonzero z i hi, F.nonzero z j hj]
      linear_combination f z * (F.transition z i j hi hj).symm) (by
      intro l hl z i _
      rw [aut l hl, show f (z+l) = factor H ψ l z * f z from hf.2 l hl z]
      exact mul_div_mul_left _ _ (mul_ne_zero (target.ne_zero hl) (exp_ne_zero _)))
  refine ⟨s, fun z i hi ↦ ?_⟩
  rw [hs z i hi]
  field_simp [F.nonzero z i hi]

/-- The quotient of the complete systems of degree three and two realizes
the *specified* positive type in degree one, with every entire section.
Its characteristic is fixed before the algebraic line is constructed. -/
theorem exists_line_with_theta_readings {J : Type} {N : LineBundle A.left J}
    {B H : RealComplexForm V} {χ ψ : V → ℂ} {a : V → J → ℂ}
    (aux : HasThetaCoords u.lattice e N B χ a) [IsPosRiemann B] (par : N.picClass.ParallelogramLaw)
    (target : IsAppellHumbert (L := u.lattice) H ψ) [IsPosRiemann H] :
    ∃ (I : Type) (_ : Fintype I) (L : LineBundle A.left I) (F : CoverFrame e L),
      (∃ (K : Type) (D : LineBundle A.left K) (b : V → K → ℂ), D.picClass = 2 • L.picClass ∧
        Nonempty (HasThetaCoords u.lattice e D (2 • H) (ψ ^ 2) b)) ∧
      (∀ v : V, (L.pull (translation (u.expMap v)).left).picClass = L.picClass →
        v ∈ RealComplexForm.dualLattice (L := u.lattice) H) ∧
      ((∀ l ∈ u.lattice, ψ (-l) = ψ l) → (L.pull (-𝟙 A).left).IsIsomorphic L) ∧
      (∀ l ∈ u.lattice, ∀ z i, F.value (z+l) i = factor H ψ l z * F.value z i) ∧
      ∀ f ∈ RealComplexForm.thetaSpace (L := u.lattice) ψ H,
        ∃ s : L.H0 ℂ, ∀ z i, LandsIn (e z) (L.opens i) → F.value z i * s.val i (.of ℂ) (e z) = f z := by
  obtain ⟨I, fi, L, F, _, rest⟩ := exists_thetaQuotient_with_readings u aux par target
  exact ⟨I, fi, L, F, rest⟩

open New.Space

/-- On the marked half-ideal torus any symmetric projective embedding
suffices to construct the signed line and the exact degree-one Weil section.
The auxiliary embedding's polarization and multiplier are unrestricted. -/
theorem exists_signedThetaQuotient_on_projective_halfIdeal {E : Type} [Field E] [CMType E] [WeilData E]
    (v : Uniformisation A (InfinitePlace E × Unit → ℂ)) (lat : v.lattice = realLattice E Unit)
    {J : Type} [Finite J] {N : LineBundle A.left J} (emb : N.IsProjEmbedding A.hom)
    (par : N.picClass.ParallelogramLaw) :
    ∃ (I : Type) (_ : Fintype I) (L : LineBundle A.left I)
      (F : CoverFrame (atGeneric (O := ℂ) v.expMap) L) (s : L.H0 ℂ),
      IsThetaQuotient v L (fockForm (InfinitePlace E × Unit))
        (canonicalMultiplier (fockForm _) (cmActionFock E Unit (traceOneStarInt E))) ∧
      HasPolarizedProjectivePower (E := E) L (atGeneric (O := ℂ) v.expMap) 2 ∧
      (L.pull (-𝟙 A).left).IsIsomorphic L ∧
      (∀ x : ComplexPoint A, (L.pull (translation x).left).picClass = L.picClass ↔ x = 0) ∧
      s ≠ 0 ∧ (∀ l ∈ idealLattice E Unit, ∀ z i,
        F.value (z + realImage l) i = ahMultiplier l z * F.value z i) ∧ ∀ z i,
        LandsIn (v.expMap z).left (L.opens i) →
          F.value z i * s.val i (.of ℂ) (v.expMap z).left = entireTheta (stdSpace E Unit).vacElem z := by
  obtain ⟨B, χ, a, aux, pos⟩ := v.appell_humbert emb par
  let H := fockForm (InfinitePlace E × Unit)
  let ψ := canonicalMultiplier H (cmActionFock E Unit (traceOneStarInt E))
  have target : IsAppellHumbert (L := v.lattice) H ψ := lat ▸
    isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E Unit)
  have : IsPosRiemann H := isPosRiemann_fockForm
  obtain ⟨I, _, L, F, quotient, ⟨K, D, b, twice, ⟨c₂⟩⟩, kernel, symm, aut, all⟩ := exists_thetaQuotient_with_readings v aux par target
  have mem : entireTheta (stdSpace E Unit).vacElem ∈ RealComplexForm.thetaSpace (L := v.lattice) ψ H := by
    rw [lat]
    exact (mem_thetaSpace_iff_isThetaFunction (cmActionFock_traceOneStarInt E Unit)).2
      (stdSpace E Unit).isThetaFunction_vacElem
  obtain ⟨s,hs⟩ := all _ mem
  refine ⟨I, inferInstance, L, F, s, quotient, ⟨K, D, b, 2 • H, ψ ^ 2, twice, ⟨lat ▸ c₂⟩, map_nsmul _ _ _⟩,
    symm (fun l _ ↦ by simp [ψ, canonicalMultiplier]), ?_, ?_, ?_, hs⟩
  · intro x
    obtain ⟨z,rfl⟩ := v.surjective x
    constructor
    · intro heq
      have dual := kernel z heq
      rw [lat] at dual target
      exact (v.eq_zero_iff z).mp (lat ▸ dualLattice_fockForm_le_realLattice target dual)
    · intro hz
      simp [hz, translation]
  · intro he
    apply (stdSpace E Unit).entireTheta_vacElem_ne_zero
    funext z
    obtain ⟨i, hi⟩ := L.exists_landsIn (v.expMap z).left
    simpa only [he, ZeroMemClass.coe_zero, Pi.zero_apply, mul_zero] using (hs z i hi).symm
  · intro l hl z i
    have hmem : realImage l ∈ v.lattice := lat ▸ mem_realLattice.mpr ⟨_, hl, rfl⟩
    simpa only [factor, H, ψ, canonicalMultiplier_realImage (cmActionFock_traceOneStarInt E Unit),
      ahMultiplier] using aut (realImage l) hmem z i

/-- On the marked half-ideal torus any symmetric projective embedding
suffices to construct the signed line and the exact degree-one Weil section.
The auxiliary embedding's polarization and multiplier are unrestricted. -/
theorem exists_signedVacuum_on_projective_halfIdeal {E : Type} [Field E] [CMType E] [WeilData E]
    (v : Uniformisation A (InfinitePlace E × Unit → ℂ)) (lat : v.lattice = realLattice E Unit)
    {J : Type} [Finite J] {N : LineBundle A.left J} (emb : N.IsProjEmbedding A.hom)
    (par : N.picClass.ParallelogramLaw) :
    ∃ (I : Type) (_ : Fintype I) (L : LineBundle A.left I)
      (F : CoverFrame (atGeneric (O := ℂ) v.expMap) L) (s : L.H0 ℂ),
      HasPolarizedProjectivePower (E := E) L (atGeneric (O := ℂ) v.expMap) 2 ∧
      (L.pull (-𝟙 A).left).IsIsomorphic L ∧
      (∀ x : ComplexPoint A, (L.pull (translation x).left).picClass = L.picClass ↔ x = 0) ∧
      s ≠ 0 ∧ (∀ l ∈ idealLattice E Unit, ∀ z i,
        F.value (z + realImage l) i = ahMultiplier l z * F.value z i) ∧ ∀ z i,
        LandsIn (v.expMap z).left (L.opens i) →
          F.value z i * s.val i (.of ℂ) (v.expMap z).left = entireTheta (stdSpace E Unit).vacElem z := by
  obtain ⟨I, fi, L, F, s, _, rest⟩ := exists_signedThetaQuotient_on_projective_halfIdeal v lat emb par
  exact ⟨I, fi, L, F, s, rest⟩

end ERH.VacuumDescent.CubicalFibreModel
