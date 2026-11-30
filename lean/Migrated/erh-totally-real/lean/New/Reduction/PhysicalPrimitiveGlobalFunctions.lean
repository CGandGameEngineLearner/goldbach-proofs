import New.Derivatives.Vacuum.StageModelFromPrincipal
import New.Reduction.PhysicalPrimitivePlaceJacobian
import Lib.Shimura.AbelianScheme.EtaleChartChange

/-! # Integral functions at the prescribed primitive CM periods -/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat TrivSqZeroExt NumberField New New.Arakelov
  New.Variety New.Space PointFn Matrix
open scoped Classical MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

open scoped TensorProduct in
/-- The full integral lattice of differential rows acquires a basis over one
finite coefficient extension. Every further coefficient extension has the same
rank, including at the primes dividing the discriminant. -/
private theorem exists_integral_row_basis (F : IntermediateField ℚ ℂ) [NumberField F]
    {I : Type} [Fintype I] (L : Submodule (𝓞 F) (I → F)) (fg : L.FG)
    (spans : Submodule.span F (L : Set (I → F)) = ⊤) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (h : F ≤ K),
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (j : K ≤ T),
        letI := (ringOfIntegersIncl (h.trans j)).toAlgebra
        Nonempty (Module.Basis I (𝓞 T) ((𝓞 T) ⊗[𝓞 F] L)) := by
  classical
  obtain ⟨J,hJ,⟨e⟩⟩ := exists_linearEquiv_pi_fractionalIdeal_of_fg L fg spans
  let N := Fin (Module.finrank F (I → F))
  let A (i : N) := (J i : Submodule (𝓞 F) F)
  have inv (i : N) : Module.Invertible (𝓞 F) (A i) :=
    inferInstanceAs (Module.Invertible _ (Units.map
      (FractionalIdeal.coeSubmoduleHom _ _).toMonoidHom (Units.mk0 (J i) (hJ i))))
  choose E nf leE basis using fun i : N ↦ exists_basis_of_invertible_extension F (A i)
  let K := F ⊔ ⨆ i, E i
  have : NumberField (⨆ i, E i : IntermediateField ℚ ℂ) :=
    { to_finiteDimensional := IntermediateField.finiteDimensional_iSup_of_finite }
  have : NumberField K := { to_finiteDimensional := IntermediateField.finiteDimensional_sup _ _ }
  refine ⟨K,inferInstance,le_sup_left,?_⟩
  intro T _ j
  let h : F ≤ T := le_sup_left.trans j
  let := (ringOfIntegersIncl h).toAlgebra
  let hom (i : N) := (basis i T (((le_iSup E i).trans le_sup_right).trans j)).some
  let d := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (𝓞 T) (𝓞 T)) e
  let t := TensorProduct.piRight (𝓞 F) (𝓞 T) (𝓞 T) (fun i : N ↦ A i)
  let l := LinearEquiv.piCongrRight fun i : N ↦
    (hom i).equivFun.trans (LinearEquiv.funUnique Unit (𝓞 T) (𝓞 T))
  have n : Module.finrank F (I → F) = Fintype.card I := Module.finrank_fintype_fun_eq_card F
  let index : I ≃ N := (Fintype.equivFin I).trans (finCongr n.symm)
  exact ⟨((Pi.basisFun (𝓞 T) N).map (d.trans (t.trans l)).symm).reindex index.symm⟩

open scoped TensorProduct in
/-- A finite family of full-rank rows over the physical field has exactly
as many integral generators as columns after a single coefficient extension.
The equality of integral spans survives every further extension. -/
private theorem exists_square_row_span (F : IntermediateField ℚ ℂ) [NumberField F]
    {I J : Type} [Fintype I] [Fintype J] (v : J → I → F)
    (rank : Submodule.span F (Set.range v) = ⊤) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (h : F ≤ K),
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (j : K ≤ T),
        ∃ b : I → I → T, Submodule.span (𝓞 T) (Set.range b) =
          Submodule.span (𝓞 T) (Set.range fun y i ↦ IntermediateField.inclusion (h.trans j) (v y i)) := by
  classical
  let L := Submodule.span (𝓞 F) (Set.range v)
  have full : Submodule.span F (L : Set (I → F)) = ⊤ := top_unique (rank ▸
    Submodule.span_mono (Submodule.subset_span (R := 𝓞 F) (s := Set.range v)))
  obtain ⟨K,nf,h,base⟩ := exists_integral_row_basis F L (Submodule.fg_span (Set.finite_range v)) full
  refine ⟨K,nf,h,?_⟩
  intro T _ j
  let φ := IntermediateField.inclusion (h.trans j)
  let := (ringOfIntegersIncl (h.trans j)).toAlgebra
  let := ((algebraMap (𝓞 T) T).comp (ringOfIntegersIncl (h.trans j))).toAlgebra
  have : IsScalarTower (𝓞 F) (𝓞 T) T := IsScalarTower.of_algebraMap_eq' rfl
  let read : (I → F) →ₗ[𝓞 F] (I → T) := {
    toFun x := fun i ↦ φ (x i)
    map_add' x y := funext fun i ↦ map_add φ _ _
    map_smul' c x := funext fun i ↦ by
      change φ ((c : F) * x i) = (ringOfIntegersIncl (h.trans j) c : T) * φ (x i)
      exact map_mul φ _ _ }
  let eval := read.comp L.subtype
  let lift := eval.liftBaseChange (𝓞 T)
  obtain ⟨B⟩ := base T j
  refine ⟨fun i ↦ lift (B i),?_⟩
  change Submodule.span (𝓞 T) (Set.range (lift ∘ B)) =
    Submodule.span (𝓞 T) (Set.range (read ∘ v))
  rw [Set.range_comp lift, ← Submodule.map_span, B.span_eq, Submodule.map_top,
    LinearMap.range_liftBaseChange]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 F)).mp x.property
    change read x.val ∈ _
    rw [← hd,map_sum]
    apply Submodule.sum_mem
    intro y _
    rw [map_smul]
    exact Submodule.smul_of_tower_mem _ (d y) (Submodule.subset_span ⟨y,rfl⟩)
  · apply Submodule.span_mono
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨v y,Submodule.subset_span ⟨y,rfl⟩⟩,rfl⟩

/-- Exact integral compression of the geometric differential matrix. A power
of the CM discriminant certifies full generic rank. The two comparison
matrices have integral coefficients, also above the discriminant. -/
private theorem integral_factorization_of_scalar_inverse (F : IntermediateField ℚ ℂ)
    [NumberField F] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix J I (𝓞 F)) (C : Matrix I J (𝓞 F)) (d : 𝓞 F) (hd : d ≠ 0)
    (hC : C * A = d • (1 : Matrix I I (𝓞 F))) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (h : F ≤ K),
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (j : K ≤ T),
        let A' := A.map (ringOfIntegersIncl (h.trans j))
        ∃ (D : Matrix I J (𝓞 T)) (E : Matrix J I (𝓞 T)),
          E * (D * A') = A' ∧ (D * A').det ≠ 0 := by
  classical
  let φ := algebraMap (𝓞 F) F
  have hd' : φ d ≠ 0 := (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hd
  have lift_inv {T : Type} [Field T] (g : 𝓞 F →+* T) (hg : g d ≠ 0) :
      ∃ H : Matrix I J T, H * A.map g = 1 := by
    refine ⟨(g d)⁻¹ • C.map g,?_⟩
    rw [Matrix.smul_mul]
    have base : C.map g * A.map g = g d • (1 : Matrix I I T) := by
      apply Matrix.ext
      intro i j
      rw [← RingHom.map_matrix_mul, hC]
      by_cases same : i = j <;> simp [same]
    rw [base,smul_smul,inv_mul_cancel₀ hg,one_smul]
  have full : Submodule.span F (Set.range (A.map φ).row) = ⊤ := by
    rw [← range_vecMulLinear, LinearMap.range_eq_top, Matrix.coe_vecMulLinear,
      Matrix.vecMul_surjective_iff_exists_left_inverse]
    exact lift_inv φ hd'
  obtain ⟨K,nf,h,rows⟩ := exists_square_row_span F (A.map φ).row full
  refine ⟨K,nf,h,?_⟩
  intro T _ j A'
  let ψ := algebraMap (𝓞 T) T
  let G := ψ.comp (ringOfIntegersIncl (h.trans j))
  obtain ⟨b,eqn⟩ := rows T j
  change Submodule.span (𝓞 T) (Set.range b) = Submodule.span (𝓞 T) (Set.range (A'.map ψ).row) at eqn
  have left (i : I) := eqn ▸ (Submodule.subset_span ⟨i,rfl⟩ :
    b i ∈ Submodule.span (𝓞 T) (Set.range b))
  have right (k : J) := eqn.symm ▸ (Submodule.subset_span ⟨k,rfl⟩ :
    (A'.map ψ).row k ∈ Submodule.span (𝓞 T) (Set.range (A'.map ψ).row))
  choose D hD using fun i ↦ (Submodule.mem_span_range_iff_exists_fun (𝓞 T)).mp (left i)
  choose E hE using fun k ↦ (Submodule.mem_span_range_iff_exists_fun (𝓞 T)).mp (right k)
  let D' : Matrix I J (𝓞 T) := Matrix.of D
  let E' : Matrix J I (𝓞 T) := Matrix.of E
  have read (i : I) (q : I) : ψ ((D' * A') i q) = b i q := by
    convert congrFun (hD i) q using 1
    simp [Matrix.mul_apply, D',map_sum,Finset.sum_apply,Algebra.smul_def,ψ]
  have rep : E' * (D' * A') = A' := by
    apply Matrix.ext
    intro k q
    apply RingOfIntegers.coe_injective (K := T)
    change ψ ((E' * (D' * A')) k q) = ψ (A' k q)
    rw [Matrix.mul_apply,map_sum]
    simpa only [E',Matrix.of_apply,map_mul,read,Finset.sum_apply,Pi.smul_apply,Algebra.smul_def,
      Matrix.row_def,Matrix.map_apply,ψ]
      using congrFun (hE k) q
  refine ⟨D',E',rep,?_⟩
  have inj : Function.Injective G := fun a b e ↦
    RingOfIntegers.ext (Subtype.ext (congrArg (fun v : T ↦ (v : ℂ)) e))
  have hg : G d ≠ 0 := (map_ne_zero_iff G inj).mpr hd
  obtain ⟨H,hH⟩ := lift_inv G hg
  have hrep : E'.map ψ * (D' * A').map ψ = A.map G :=
    Matrix.ext fun k q ↦ (RingHom.map_matrix_mul _ _ _ _ _).symm.trans
      (congrArg (fun A : Matrix J I (𝓞 T) ↦ ψ (A k q)) rep)
  have inv : (H * E'.map ψ) * (D' * A').map ψ = 1 := by rw [Matrix.mul_assoc,hrep,hH]
  have nz := Matrix.isUnit_det_of_left_inverse inv
  intro eq0
  exact nz.ne_zero ((ψ.map_det _).symm.trans ((congrArg ψ eq0).trans (map_zero ψ)))

/-- A power of the specified denominator clears a left inverse if some full
minor survives at every maximal ideal away from it. -/
private theorem clear_minor_ideal {R I T : Type} [CommRing R] [IsJacobsonRing R]
    [Fintype I] [DecidableEq I] [Fintype T] (A : Matrix T I R) (d : R)
    (h : ∀ Q : Ideal R, Q.IsMaximal → d ∉ Q → ∃ j : I → T, (A.submatrix j id).det ∉ Q) :
    ∃ (n : ℕ) (C : Matrix I T R), C * A = d ^ n • (1 : Matrix I I R) := by
  classical
  let J : Ideal R := {
    carrier := {a | ∃ B : Matrix I T R, B * A = a • (1 : Matrix I I R)}
    zero_mem' := ⟨0, by simp⟩
    add_mem' := fun ⟨B,hB⟩ ⟨C,hC⟩ ↦ ⟨B + C,by rw [Matrix.add_mul,hB,hC,add_smul]⟩
    smul_mem' := fun c _ ⟨B,hB⟩ ↦ ⟨c • B,by rw [Matrix.smul_mul,hB,smul_smul]; rfl⟩ }
  have hd : d ∈ J.radical := by
    rw [J.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    intro Q ⟨le,hm⟩
    by_contra hn
    obtain ⟨j,hj⟩ := h Q hm hn
    let S := (1 : Matrix T T R).submatrix j id
    have sub : S * A = A.submatrix j id := Matrix.one_submatrix_mul j (Equiv.refl T) A
    exact hj (le (show (A.submatrix j id).det ∈ J from
      ⟨(A.submatrix j id).adjugate * S,by rw [Matrix.mul_assoc,sub,Matrix.adjugate_mul]⟩))
  obtain ⟨n,hn⟩ := hd
  exact ⟨n,hn⟩

private theorem gradient_on_dual_points {X S : Scheme.{0}} {f : X ⟶ S} {R I : Type}
    [CommRing R] [Fintype I] [DecidableEq I] {V : X.Opens} {z : I → Γ(X,V)}
    (aff : IsAffineOpen V) (chart : IsEtaleChart f V z)
    (u : Spec (of R) ⟶ X) (h : LandsIn u V) (y : Spec (of (TrivSqZeroExt R R)) ⟶ X)
    (hy : sqZeroReduction R R ≫ y = u) (fy : y ≫ f = specMap (inlHom R R) ≫ u ≫ f)
    (b : Γ(X,V)) :
    (ofSection b _ y).snd = ∑ j, ofSection (chart.gradient aff j b) _ u * (ofSection (z j) _ y).snd := by
  let inc := ofHom (inlHom R R)
  let red := ofHom (fstHom R R R).toRingHom
  let y₀ : Over.mk (Spec.map inc ≫ u ≫ f) ⟶ Over.mk f := Over.homMk (Spec.map inc ≫ u) (Category.assoc ..)
  let y₁ : Over.mk (Spec.map inc ≫ u ≫ f) ⟶ Over.mk f := Over.homMk y fy
  have zero (a : Γ(X,V)) : ofSection a _ y₀.left = inl (ofSection a _ u) :=
    isRegularOn_ofSection a inc u h
  have comp : inc ≫ red = 𝟙 _ := CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  have reduced : Spec.map red ≫ y₁.left = Spec.map red ≫ y₀.left := by
    change Spec.map red ≫ y = Spec.map red ≫ Spec.map inc ≫ u
    rw [← Category.assoc,← Spec.map_comp,comp,Spec.map_id,Category.id_comp]
    exact hy
  have expansion := chart.ofSection_eq_add_gradient aff y₀ y₁ (h.comp _) reduced b
  change ofSection b _ y = _ at expansion
  rw [expansion,zero,snd_add,snd_inl,zero_add,snd_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [zero,zero,snd_mul,snd_inl,smul_zero,zero_add,snd_sub,snd_inl,sub_zero,fst_inl]
  exact mul_comm _ _

/-- Over a local domain the prescribed integral jets may be dependent in the
special fibre. If the old étale coordinate rows are integral combinations of
the new rows, cancellation over the domain still gives a unit Jacobian. -/
private theorem etale_of_recovered_rows {X S : Scheme.{0}} {f : X ⟶ S} {R I : Type}
    [CommRing R] [IsDomain R] [IsLocalRing R] [Fintype I] [DecidableEq I]
    (u : Spec (of R) ⟶ X) (v : I → (Spec (of (TrivSqZeroExt R R)) ⟶ X))
    (base : ∀ j, sqZeroReduction R R ≫ v j = u)
    (overBase : ∀ j, v j ≫ f = specMap (inlHom R R) ≫ u ≫ f)
    {W : X.Opens} (raw : I → Γ(X,W)) (hit : LandsIn u W) (et : IsEtaleChart f W raw)
    (b : I → Γ(X,⊤)) (E : Matrix I I R)
    (recovers : E * (Matrix.of fun i j ↦ (ofSection (b i) _ (v j)).snd) =
      Matrix.of fun i j ↦ (ofSection (raw i) _ (v j)).snd)
    (nz : (Matrix.of fun i j ↦ (ofSection (b i) _ (v j)).snd).det ≠ 0) :
    ∃ V : X.Opens, LandsIn u V ∧ IsEtaleChart f V
      (fun i ↦ X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (b i)) := by
  obtain ⟨O,aff,mem,sub⟩ := exists_isAffineOpen_mem_and_subset (landsIn_iff_mem.mp hit)
  let y (i) := X.presheaf.map (homOfLE sub).op (raw i)
  let z (i) := X.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (b i)
  have chart : IsEtaleChart f O y := et.mono sub
  have inside : LandsIn u O := landsIn_iff_mem.mpr mem
  let D := Matrix.of fun i j ↦ chart.gradient aff j (z i)
  let eval := (evalSection u inside).hom
  let J := eval.mapMatrix D
  let A := Matrix.of fun i j ↦ (ofSection (raw i) _ (v j)).snd
  let B := Matrix.of fun i j ↦ (ofSection (b i) _ (v j)).snd
  have prod : J * A = B := by
    apply Matrix.ext
    intro i j
    have iv : LandsIn (v j) O := (isSqZeroExt_fstHom (R := R) (M := R)).landsIn_of_comp
      ((base j).symm ▸ inside)
    have row := gradient_on_dual_points aff chart u inside (v j) (base j) (overBase j) (z i)
    have old (k) : ofSection (y k) _ (v j) = ofSection (raw k) _ (v j) := ofSection_map _ _ iv
    rw [show ofSection (z i) _ (v j) = ofSection (b i) _ (v j) from ofSection_map _ _ iv] at row
    change (∑ k, eval (D i k) * A k j) = _
    simpa only [old,A,B,D,eval,ofSection_eq inside,Matrix.of_apply] using row.symm
  change B.det ≠ 0 at nz
  change E * B = A at recovers
  have adet : A.det ≠ 0 := fun zero ↦ nz (by rw [← prod,Matrix.det_mul,zero,mul_zero])
  have inv : E * J = 1 := (Matrix.isRegular_of_isLeftRegular_det
    (isRegular_iff_ne_zero.mpr adet).left).right (show (E * J) * A = 1 * A by
      rw [Matrix.mul_assoc,prod,recovers,Matrix.one_mul])
  have unit : IsUnit (ofSection D.det _ u) := by
    rw [ofSection_eq inside]
    change IsUnit (eval D.det)
    rw [RingHom.map_det]
    exact Matrix.isUnit_det_of_left_inverse inv
  refine ⟨X.basicOpen D.det,(landsIn_basicOpen inside _).mpr unit,?_⟩
  convert chart.of_basicOpen_jacobian aff z using 1
  funext i
  exact X.presheaf.map_comp_apply (homOfLE (le_top : O ≤ ⊤)).op (homOfLE (X.basicOpen_le D.det)).op (b i)

/-- Over a local base, any étale chart detects a unit
Jacobian already read in other regular functions, along the same dual points. -/
theorem isUnit_jetMatrix_of_etaleChart {X S A : Scheme.{0}} {f : X ⟶ S}
    {R I : Type} [CommRing R] [IsLocalRing R] [Fintype I] [DecidableEq I]
    (π : X ⟶ A) (u : Spec (of R) ⟶ X) (y : I → (Spec (of (TrivSqZeroExt R R)) ⟶ X))
    (based : ∀ i, sqZeroReduction R R ≫ y i = u)
    (overBase : ∀ i, y i ≫ f = specMap (inlHom R R) ≫ u ≫ f)
    {W : X.Opens} (r : I → Γ(X,W)) (hw : LandsIn u W)
    (chart : IsEtaleChart f W r)
    {V : A.Opens} (b : I → Γ(A,V)) (hv : LandsIn (u ≫ π) V)
    (unit : IsUnit (Matrix.of fun i j ↦ (ofSection (b i) _ (y j ≫ π)).snd)) :
    IsUnit (Matrix.of fun i j ↦ (ofSection (r i) _ (y j)).snd) := by
  have hit := landsIn_inf.mpr ⟨hw,landsIn_preimage.mpr hv⟩
  obtain ⟨O,aff,mem,sub⟩ := exists_isAffineOpen_mem_and_subset (landsIn_iff_mem.mp hit)
  have hO : LandsIn u O := landsIn_iff_mem.mpr mem
  have inO (j) : LandsIn (y j) O := (isSqZeroExt_fstHom (R := R) (M := R)).landsIn_of_comp
    ((based j).symm ▸ hO)
  let α := sub.trans (inf_le_left : W ⊓ π ⁻¹ᵁ V ≤ W)
  let β := sub.trans (inf_le_right : W ⊓ π ⁻¹ᵁ V ≤ π ⁻¹ᵁ V)
  let coords (i : I) := X.presheaf.map (homOfLE α).op (r i)
  let chart' : IsEtaleChart f O coords := chart.mono α
  let raw (i : I) := π.appLE V O β (b i)
  let J := Matrix.of fun i j ↦ ofSection (chart'.gradient aff j (raw i)) _ u
  let G := Matrix.of fun i j ↦ (ofSection (r i) _ (y j)).snd
  have prod : (Matrix.of fun i j ↦ (ofSection (b i) _ (y j ≫ π)).snd) = J * G := by
    ext i j
    have hr (l : I) : ofSection (coords l) _ (y j) = ofSection (r l) _ (y j) :=
      ofSection_map _ _ (inO j)
    change (ofSection (b i) _ (y j ≫ π)).snd = ∑ l, J i l * G l j
    rw [← ofSection_appLE π β (b i) (inO j),gradient_on_dual_points aff chart' u hO (y j) (based j) (overBase j)]
    simp only [hr]
    rfl
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp unit
  rw [prod,Matrix.det_mul] at hd
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hd)

/-- All primitive integral tangent points lift to any neighborhood containing
the full identity. Their complexifications are the jets of the given
exponential in the originally specified primitive CM directions. -/
theorem physicalPrimitive_jets_on_origin_open (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let L := G.principal.model G.parallelogram
    let e := markedExpMap (M := L) G.uniformisation
    let σ := M.F.val.toRingHom.comp (algebraMap (𝓞 M.F) M.F)
    ∀ (U : G.principal.group.left.Opens) (z : Spec (of (𝓞 M.F)) ⟶ U), z ≫ U.ι = L.origin →
      ∃ Y : P.Φ s → (Spec (of (TrivSqZeroExt (𝓞 M.F) (𝓞 M.F))) ⟶ U),
        ∀ τ, sqZeroReduction (𝓞 M.F) (𝓞 M.F) ≫ Y τ = z ∧
          (Y τ ≫ U.ι) ≫ G.principal.group.hom = intDualBase M.F ∧
          IsJet (fun v ↦ (e v).left) 0 (LinearMap.applyₗ (Pi.single (τ,()) ((physicalPrimitiveCoordinates P s).scale τ)))
            (specMap (dualMap σ) ≫ Y τ ≫ U.ι) := by
  intro M G L e σ U z hz
  choose y hy _ jet using physicalPrimitiveCoordinates_jets P s
  have comp : sqZeroReduction (𝓞 M.F) (𝓞 M.F) ≫ intDualBase M.F = 𝟙 _ := by
    rw [sqZeroReduction,specMap,intDualBase,← Spec.map_comp]
    exact (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))).trans (Spec.map_id _)
  have based (τ) : sqZeroReduction (𝓞 M.F) (𝓞 M.F) ≫ (y τ).left = L.origin := by
    rw [(hy τ).map_comp_left,← comp_zeroSection,comp,Category.id_comp]
    rfl
  have lands (τ) : LandsIn (y τ).left U := by
    apply (isSqZeroExt_fstHom (R := 𝓞 M.F) (M := 𝓞 M.F)).landsIn_of_comp
    change LandsIn (sqZeroReduction (𝓞 M.F) (𝓞 M.F) ≫ (y τ).left) U
    rw [based,← hz,← landsIn_preimage,U.ι_preimage_self]
    exact landsIn_top
  let Y (τ) := IsOpenImmersion.lift U.ι (y τ).left (by rw [U.range_ι]; rintro _ ⟨a,rfl⟩; exact lands τ trivial)
  have lift (τ) : Y τ ≫ U.ι = (y τ).left := IsOpenImmersion.lift_fac ..
  refine ⟨Y,fun τ ↦ ⟨(cancel_mono U.ι).mp (by rw [Category.assoc,lift,based,hz]),by rw [lift]; exact (y τ).w,?_⟩⟩
  have inclus : dualIncl M.F = dualMap (algebraMap (𝓞 M.F) M.F) := RingHom.ext fun _ ↦ rfl
  have src : specMap (dualMap σ) = specMap (dualMap M.F.val.toRingHom) ≫ specMap (dualIncl M.F) := by
    simp only [σ,inclus,specMap,← Spec.map_comp,← ofHom_comp,← dualMap_comp]
  have eqn : specMap (dualMap σ) ≫ Y τ ≫ U.ι =
      specMap (dualMap M.F.val.toRingHom) ≫ (genericTangent G.principal.group (y τ)).left := by
    rw [lift,src,Category.assoc]
    rfl
  exact eqn.symm ▸ jet τ

private theorem red_dual_natural {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) :
    sqZeroReduction S S ≫ specMap (dualMap g) = specMap g ≫ sqZeroReduction R R := by
  simp only [sqZeroReduction,specMap,← Spec.map_comp,← ofHom_comp,fstHom_comp_dualMap]

private theorem inc_dual_natural {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) :
    specMap (dualMap g) ≫ specMap (inlHom R R) = specMap (inlHom S S) ≫ specMap g := by
  simp only [specMap,← Spec.map_comp,← ofHom_comp,dualMap_comp_inlHom]

open CategoryTheory.Limits in
/-- Pull the integral generating rows back to the indicated field of
definition. The coefficients give one tuple of regular functions. At each
local reading recovering the old chart rows gives an étale chart for that
same tuple. -/
private theorem etale_functions_of_integral_factorization
    {R O I J : Type} [CommRing R] [CommRing O] [Fintype I] [DecidableEq I] [Fintype J]
    {X : Scheme.{0}} (f : X ⟶ Spec (of R)) (z : Spec (of R) ⟶ X)
    (Y : I → (Spec (of (TrivSqZeroExt R R)) ⟶ X))
    (base : ∀ i, sqZeroReduction R R ≫ Y i = z)
    (overBase : ∀ i, Y i ≫ f = specMap (inlHom R R))
    (r : J → Γ(X,⊤)) (g : R →+* O) (D : Matrix I J O) (E : Matrix J I O)
    (A : Matrix J I O) (value : ∀ t i, A t i = g (ofSection (r t) _ (Y i)).snd)
    (recovers : E * (D * A) = A) (nz : (D * A).det ≠ 0) :
    let X' := pullback f (specMap g)
    let π := pullback.fst f (specMap g)
    let f' := pullback.snd f (specMap g)
    ∃ b : I → Γ(X',⊤), ∀ (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V]
      (β : O →+* V), Function.Injective β → ∀ (u : Spec (of V) ⟶ X'),
      u ≫ π = specMap (β.comp g) ≫ z → u ≫ f' = specMap β →
      (∃ (W : X.Opens) (j : I → J), LandsIn (specMap (β.comp g) ≫ z) W ∧
        IsEtaleChart f W (fun i ↦ X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (r (j i)))) →
      ∃ W : X'.Opens, LandsIn u W ∧
        IsEtaleChart f' W (fun i ↦ X'.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (b i)) := by
  intro X' π f'
  let c (d : O) : Γ(X',⊤) := baseSection (Over.mk f') d
  let b (i : I) : Γ(X',⊤) := ∑ t, c (D i t) * (π.appTop (r t) : Γ(X',⊤))
  refine ⟨b,?_⟩
  intro V _ _ _ β inj u uπ uf hchart
  obtain ⟨W,j,hit,et⟩ := hchart
  let α := β.comp g
  let inc := specMap (inlHom V V)
  have comp : specMap α = specMap β ≫ specMap g := Spec.map_comp _ _
  let h (i : I) : (specMap (dualMap α) ≫ Y i) ≫ f = (inc ≫ specMap β) ≫ specMap g := by
    rw [Category.assoc,overBase,inc_dual_natural,Category.assoc,← comp]
  let v (i : I) := pullback.lift _ _ (h i)
  have vπ (i) : v i ≫ π = specMap (dualMap α) ≫ Y i := pullback.lift_fst ..
  have vf (i) : v i ≫ f' = inc ≫ specMap β := pullback.lift_snd ..
  have reduced (i) : sqZeroReduction V V ≫ v i = u := by
    apply pullback.hom_ext
    · change (sqZeroReduction V V ≫ v i) ≫ π = u ≫ π
      rw [Category.assoc,vπ,← Category.assoc,red_dual_natural,Category.assoc,base,uπ]
    · change (sqZeroReduction V V ≫ v i) ≫ f' = u ≫ f'
      rw [Category.assoc,vf,← Category.assoc,uf]
      change (specMap _ ≫ specMap _) ≫ _ = _
      simp only [specMap,← Spec.map_comp,← ofHom_comp]
      rfl
  have fbase (i) : v i ≫ f' = inc ≫ u ≫ f' := by rw [vf,uf]
  have rread (t i) : (ofSection (π.appTop (r t)) _ (v i)).snd = β (A t i) := by
    rw [ofSection_appTop,vπ,isRegularOn_ofSection (r t) (ofHom (dualMap α)) (Y i) landsIn_top]
    exact (snd_dualMap α _).trans (congrArg β (value t i).symm)
  have bread (i k) : (ofSection (b i) _ (v k)).snd = β ((D * A) i k) := by
    let ev := (evalSection (v k) landsIn_top).hom
    have const (d) : ev (c d) = inl (β d) := (ofSection_eq landsIn_top _).symm.trans
      (ofSection_baseSection (A := Over.mk f') d (v k)
        (χ := ofHom ((inlHom V V).comp β)) ((vf k).trans (Spec.map_comp _ _).symm))
    have coeff (t) : (ev (π.appTop (r t))).snd = β (A t k) :=
      (congrArg snd (ofSection_eq landsIn_top _).symm).trans (rread t k)
    rw [ofSection_eq landsIn_top]
    change (ev (∑ t, c (D i t) * (π.appTop (r t) : Γ(X',⊤)))).snd = _
    simp only [map_sum,map_mul,const,snd_sum,snd_mul,fst_inl,snd_inl,smul_zero,add_zero,coeff,
      smul_eq_mul,Matrix.mul_apply]
  let raw (i : I) := π.app W (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (r (j i)))
  have inside : LandsIn u (π ⁻¹ᵁ W) := landsIn_preimage.mpr (uπ.symm ▸ hit)
  have rawEt : IsEtaleChart f' (π ⁻¹ᵁ W) raw :=
    StageModelFromPrincipal.isEtaleChart_pullback (specMap g) (Equiv.refl I) et
  have old (i k) : (ofSection (raw i) _ (v k)).snd = β (A (j i) k) := by
    have mem : LandsIn (v k) (π ⁻¹ᵁ W) := (isSqZeroExt_fstHom (R := V) (M := V)).landsIn_of_comp ((reduced k).symm ▸ inside)
    have proj : LandsIn (v k ≫ π) W := landsIn_preimage.mp mem
    change (ofSection (π.app W _) _ (v k)).snd = _
    rw [Scheme.Hom.app_eq_appLE,ofSection_appLE π le_rfl _ mem,ofSection_map _ _ proj]
    exact rread (j i) k
  apply etale_of_recovered_rows u v reduced fbase raw inside rawEt b ((E.submatrix j id).map β)
  · apply Matrix.ext
    intro i k
    simp only [Matrix.mul_apply,Matrix.map_apply,Matrix.submatrix_apply,Matrix.of_apply,bread,old,id_eq]
    simpa only [Matrix.mul_apply,map_sum,map_mul] using congrArg (fun L : Matrix J I O ↦ β (L (j i) k)) recovers
  · have eqn : (Matrix.of fun i k ↦ (ofSection (b i) _ (v k)).snd) = (D * A).map β :=
      Matrix.ext bread
    rw [eqn]
    exact (β.map_det (D * A)) ▸ (map_ne_zero_iff β inj).mpr nz

private theorem physical_minor_at_place (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hu : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let L := G.principal.model G.parallelogram
    let e := markedExpMap (M := L) G.uniformisation
    let R := embValRing (p := p)
    let σ := M.F.val.toRingHom.comp (algebraMap (𝓞 M.F) M.F)
    let ρ : 𝓞 M.F →+* R := σ.codRestrict R.toSubring (norm_ringOfIntegers_le (ιₚ.comp M.F.val.toRingHom))
    let I := Fin (Fintype.card (P.Φ s))
    let η := Fintype.equivFin (P.Φ s)
    ∀ (U : G.principal.group.left.Opens) (z : Spec (of (𝓞 M.F)) ⟶ U), z ≫ U.ι = L.origin →
      ∀ (Y : P.Φ s → (Spec (of (TrivSqZeroExt (𝓞 M.F) (𝓞 M.F))) ⟶ U)),
      (∀ τ, sqZeroReduction (𝓞 M.F) (𝓞 M.F) ≫ Y τ = z ∧
        (Y τ ≫ U.ι) ≫ G.principal.group.hom = intDualBase M.F ∧
        IsJet (fun v ↦ (e v).left) 0 (LinearMap.applyₗ (Pi.single (τ,()) ((physicalPrimitiveCoordinates P s).scale τ)))
          (specMap (dualMap σ) ≫ Y τ ≫ U.ι)) →
      ∀ (W : (U : Scheme).Opens) (r : I → Γ(U,⊤)),
        LandsIn (specMap ρ ≫ z) W →
        IsEtaleChart (U.ι ≫ G.principal.group.hom) W
          (fun i ↦ (U : Scheme).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (r i)) →
        IsUnit ((Matrix.of fun i j ↦ (ofSection (r i) _ (Y (η.symm j))).snd).map ρ) := by
  intro M G L e R σ ρ I η U z hz Y hy W r hit chart
  obtain ⟨V,b,B,hV,_,unit,der⟩ := physicalPrimitive_placeJacobian P s p hu
  let q := integralBase M.F.val.toRingHom p
  let u := specMap ρ ≫ z
  let v (j : I) := specMap (dualMap ρ) ≫ Y (η.symm j)
  have base0 : z ≫ U.ι ≫ G.principal.group.hom = 𝟙 _ := by
    rw [← Category.assoc,hz]
    exact (0 : Over.mk (𝟙 _) ⟶ G.principal.group).w
  have based (j) : sqZeroReduction R R ≫ v j = u := by
    dsimp only [v,u]
    rw [← Category.assoc,red_dual_natural,Category.assoc,(hy _).1]
  have overBase (j) : v j ≫ U.ι ≫ G.principal.group.hom =
      specMap (inlHom R R) ≫ u ≫ U.ι ≫ G.principal.group.hom := by
    dsimp only [v,u]
    rw [Category.assoc,← Category.assoc (Y _) U.ι,(hy _).2.1]
    rw [Category.assoc,base0,Category.comp_id]
    exact inc_dual_natural ρ
  have u0 : u ≫ U.ι = (0 : Over.mk q ⟶ G.principal.group).left := by
    dsimp only [u]
    rw [Category.assoc,hz]
    exact comp_zeroSection (A := G.principal.group) q
  have rawHit : LandsIn (u ≫ U.ι) V := u0 ▸ hV
  have rawV (j) : LandsIn (v j ≫ U.ι) V := by
    apply (isSqZeroExt_fstHom (R := R) (M := R)).landsIn_of_comp
    change LandsIn (sqZeroReduction R R ≫ v j ≫ U.ι) V
    rwa [← Category.assoc,based]
  have complexOrigin : LandsIn (e 0).left V := by
    rw [map_zero,← comp_zeroSection]
    change LandsIn (complexBase M.F.val.toRingHom ≫ zeroSection G.principal.group) V
    have hc : specMap R.subtype ≫ q = complexBase M.F.val.toRingHom := (Spec.map_comp _ _).symm
    rw [← hc,Category.assoc,comp_zeroSection]
    exact hV.comp _
  have cmp (j) : specMap (dualMap R.subtype) ≫ v j ≫ U.ι = specMap (dualMap σ) ≫ Y (η.symm j) ≫ U.ι := by
    simp only [v,Category.assoc,specMap,← Spec.map_comp_assoc,← ofHom_comp,← dualMap_comp]
    rfl
  have rawEq : (Matrix.of fun i j ↦ (ofSection (b i) _ (v j ≫ U.ι)).snd) = B := by
    apply Matrix.ext
    intro i j
    apply Subtype.val_injective
    let τ := η.symm j
    have nat := isRegularOn_ofSection (b i) (ofHom (dualMap R.subtype)) (v j ≫ U.ι) (rawV j)
    have jet := (hy τ).2.2.ofSection_eq complexOrigin (b i)
    have ev := nat.symm.trans ((congrArg (ofSection (b i) (of (TrivSqZeroExt ℂ ℂ))) (cmp j)).trans jet)
    have read := congrArg snd ev
    simp only [snd_add,snd_inl,snd_inr,zero_add,LinearMap.applyₗ_apply_apply,
      ContinuousLinearMap.coe_coe] at read
    have expr (a) : (e a).left = atGeneric G.uniformisation.expMap a ≫
        ((Over.mapPullbackAdj (complexBase M.F.val.toRingHom)).counit.app G.principal.group).left :=
      complexPointEquiv_left _ _
    have ref := der i τ
    rw [show (Fintype.equivFin (P.Φ s)) τ = j from η.apply_symm_apply j] at ref
    let d : P.Φ s × Unit → ℂ := Pi.single (τ, ()) ((physicalPrimitiveCoordinates P s).scale τ)
    have functions : (fun a ↦ ofSection (b i) (of ℂ) (e a).left) =
        fun a ↦ ofSection (b i) (of ℂ) (atGeneric G.uniformisation.expMap a ≫
          ((Over.mapPullbackAdj (complexBase M.F.val.toRingHom)).counit.app G.principal.group).left) :=
      funext fun a ↦ congrArg (ofSection (b i) (of ℂ)) (expr a)
    exact (snd_dualMap R.subtype _).symm.trans (read.trans
      ((congrArg (fun g ↦ fderiv ℂ g 0 d) functions).trans ref.symm))
  have good := isUnit_jetMatrix_of_etaleChart U.ι u v based overBase _ hit chart b rawHit (rawEq.symm ▸ unit)
  have atPlace (i j : I) :
      ofSection ((U : Scheme).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (r i)) _ (v j) =
        ofSection (r i) _ (v j) :=
    ofSection_map _ _ ((isSqZeroExt_fstHom (R := R) (M := R)).landsIn_of_comp ((based j).symm ▸ hit))
  simp only [atPlace] at good
  convert good using 1
  apply Matrix.ext
  intro i j
  exact (snd_dualMap ρ _).symm.trans (congrArg snd (isRegularOn_ofSection (r i)
    (ofHom (dualMap ρ)) (Y (η.symm j)) landsIn_top)).symm

private theorem jacobson_integers (F : Type) [Field F] [NumberField F] : IsJacobsonRing (𝓞 F) := by
  let : IsJacobsonRing ℤ := by
    apply isJacobsonRing_iff_prime_eq.mpr
    intro Q hQ
    by_cases ne : Q = ⊥
    · subst Q
      apply le_antisymm _ bot_le
      intro x hx
      rw [Ideal.jacobson_bot] at hx
      rcases Int.isUnit_iff.mp (Ring.mem_jacobson_iff.mp hx x) with h | h
      · exact Ideal.mem_bot.mpr (mul_self_eq_zero.mp (by linarith))
      · nlinarith [sq_nonneg x]
    · let := hQ.isMaximal ne
      exact Ideal.jacobson_eq_self_of_isMaximal
  exact isJacobsonRing_of_isIntegral (R := ℤ)

/-- The single matrix of integral primitive jets has a left inverse after
inverting the discriminant of the CM field. All entries and the exponent
are fixed before the choice of finite place. -/
private theorem physical_clear_primitive_matrix (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let L := G.principal.model G.parallelogram
    let e := markedExpMap (M := L) G.uniformisation
    let σ := M.F.val.toRingHom.comp (algebraMap (𝓞 M.F) M.F)
    let I := Fin (Fintype.card (P.Φ s))
    let η := Fintype.equivFin (P.Φ s)
    ∀ (U : G.principal.group.left.Opens) (z : Spec (of (𝓞 M.F)) ⟶ U), z ≫ U.ι = L.origin →
      ∀ (Y : P.Φ s → (Spec (of (TrivSqZeroExt (𝓞 M.F) (𝓞 M.F))) ⟶ U)),
      (∀ τ, sqZeroReduction (𝓞 M.F) (𝓞 M.F) ≫ Y τ = z ∧
        (Y τ ≫ U.ι) ≫ G.principal.group.hom = intDualBase M.F ∧
        IsJet (fun v ↦ (e v).left) 0 (LinearMap.applyₗ (Pi.single (τ,()) ((physicalPrimitiveCoordinates P s).scale τ)))
          (specMap (dualMap σ) ≫ Y τ ≫ U.ι)) →
      ∀ (T : Type) [Fintype T] (r : T → Γ(U,⊤)),
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ∃ (W : (U : Scheme).Opens) (j : I ↪ T),
          LandsIn (integralBase M.F.val.toRingHom p ≫ z) W ∧
          IsEtaleChart (U.ι ≫ G.principal.group.hom) W
            (fun i ↦ (U : Scheme).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (r (j i)))) →
      ∃ (n : ℕ) (C : Matrix I T (𝓞 M.F)),
        C * (Matrix.of fun i j ↦ (ofSection (r i) _ (Y (η.symm j))).snd) =
          (NumberField.discr (P.E s) : 𝓞 M.F) ^ n • (1 : Matrix I I (𝓞 M.F)) := by
  intro M G L e σ I η U z hz Y hy T _ r charts
  let := jacobson_integers M.F
  let A := Matrix.of fun (i : T) (j : I) ↦ (ofSection (r i) _ (Y (η.symm j))).snd
  apply clear_minor_ideal A
  intro Q hm away
  have hQ0 : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField M.F)
  obtain ⟨p,hp,hpQ⟩ := ERH.MarkedCotangent.exists_prime_natCast_mem hm.isPrime (Ideal.absNorm Q)
    (mt Ideal.absNorm_eq_zero_iff.1 hQ0) (Ideal.absNorm_mem Q)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨pl,hpl⟩ := IntegralCMStage.exists_padicPlace_of_prime p Q hpQ
  let : PadicPlace p := pl
  have unr : ¬(p : ℤ) ∣ NumberField.discr (P.E s) := by
    rintro ⟨a,ha⟩
    apply away
    rw [ha,Int.cast_mul,Int.cast_natCast]
    exact Q.mul_mem_right _ hpQ
  let R := embValRing (p := p)
  let ρ : 𝓞 M.F →+* R := σ.codRestrict R.toSubring (norm_ringOfIntegers_le (ιₚ.comp M.F.val.toRingHom))
  obtain ⟨W,j,hit,et⟩ := charts p
  have mat := physical_minor_at_place P s p (fun _ h ↦ ramificationIdx_eq_one_of_not_dvd_discr unr h)
    U z hz Y hy W (fun i ↦ r (j i)) hit et
  have det : IsUnit (ρ ((A.submatrix j id).det)) := by
    rw [RingHom.map_det]
    exact (Matrix.isUnit_iff_isUnit_det _).mp mat
  refine ⟨j,fun hm ↦ ?_⟩
  have nz := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr det
  apply nz
  rw [IsLocalRing.residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff]
  exact (hpl _).mp hm

private theorem centered_matrix_functions {R I T : Type} [CommRing R] [Fintype I]
    [DecidableEq I] [Fintype T] {X : Scheme.{0}} (f : X ⟶ Spec (of R))
    (z : Spec (of R) ⟶ X) (hz : z ≫ f = 𝟙 _)
    (Y : I → (Spec (of (TrivSqZeroExt R R)) ⟶ X)) (base : ∀ j, sqZeroReduction R R ≫ Y j = z)
    (overBase : ∀ j, Y j ≫ f = specMap (inlHom R R)) (r : T → Γ(X,⊤))
    (a : R) (C : Matrix I T R)
    (clear : C * (Matrix.of fun i j ↦ (ofSection (r i) _ (Y j)).snd) = a • (1 : Matrix I I R)) :
    ∃ b : I → Γ(X,⊤), (∀ i, ofSection (b i) _ z = 0) ∧
      ∀ i j, ofSection (b i) _ (Y j) = inr (if i = j then a else 0) := by
  classical
  let const (a : R) : Γ(X,⊤) := baseSection (Over.mk f) a
  let v (i) : Γ(X,⊤) := ∑ t, const (C i t) * r t
  let val := (evalSection z landsIn_top).hom
  let b (i) := v i - const (val (v i))
  have zbase (c : R) : val (const c) = c := by
    rw [show val (const c) = ofSection (const c) _ z from (ofSection_eq landsIn_top _).symm]
    exact ofSection_baseSection (A := Over.mk f) c z (χ := 𝟙 (of R)) (hz.trans (Spec.map_id _).symm)
  have center (i) : ofSection (b i) _ z = 0 := by
    rw [ofSection_eq landsIn_top]
    change val (v i - const (val (v i))) = 0
    rw [map_sub,zbase,sub_self]
  refine ⟨b,center,fun i j ↦ ?_⟩
  have evaluate (c : R) : (evalSection (Y j) landsIn_top).hom (const c) = inl c := by
    rw [← ofSection_eq landsIn_top]
    exact ofSection_baseSection (A := Over.mk f) c (Y j) (χ := ofHom (inlHom R R)) (overBase j)
  apply TrivSqZeroExt.ext
  · have h := isRegularOn_ofSection (b i) (ofHom (fstHom R R R).toRingHom) (Y j) landsIn_top
    change ofSection (b i) _ (sqZeroReduction R R ≫ Y j) = (ofSection (b i) _ (Y j)).fst at h
    rw [base,center] at h
    exact h.symm
  · have col := congrArg (fun M : Matrix I I R ↦ M i j) clear
    change (ofSection (b i) _ (Y j)).snd = if i = j then a else 0
    rw [ofSection_eq landsIn_top]
    change ((evalSection (Y j) landsIn_top).hom (v i - const (val (v i)))).snd = _
    simp only [map_sub,evaluate,snd_sub,snd_inl,sub_zero,v,map_sum,map_mul,snd_sum,snd_mul,
      fst_inl,snd_inl,smul_zero,add_zero,smul_eq_mul]
    have h (t : T) : (evalSection (Y j) landsIn_top).hom (r t) = ofSection (r t) _ (Y j) :=
      (ofSection_eq landsIn_top _).symm
    simp only [h]
    simpa [Matrix.mul_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,mul_ite] using col

/-- The actual local étale minors of the physical frame and their values on the
marked integral jets admit a square family of integral row generators over a
single field and every further extension. The full family is recovered by
integral combinations also above the ramified primes. -/
theorem physicalIntegralModel_cotangentRowFamily (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let D := G.principal
    let L := D.model G.parallelogram
    let e := markedExpMap (M := L) G.uniformisation
    let σ := M.F.val.toRingHom.comp (algebraMap (𝓞 M.F) M.F)
    let I := Fin (Fintype.card (P.Φ s))
    let η := Fintype.equivFin (P.Φ s)
    ∃ (U : D.group.left.Opens) (z : Spec (of (𝓞 M.F)) ⟶ U) (w : D.chart → PointFn U)
      (c : Γ(U,⊤)) (H : (P.Φ s × Unit → ℂ) → ℂ),
      z ≫ U.ι = L.origin ∧ (D.line.pull U.ι).IsFrame w ∧ H 0 = 1 ∧
      (∀ i (B : CommRingCat) (b : Spec B ⟶ Spec (of (𝓞 M.F))), LandsIn (b ≫ L.origin) (D.line.opens i) →
        w i B (b ≫ z) = D.rigidification i B b) ∧
      (∀ i (B : CommRingCat) (x : Spec B ⟶ U), LandsIn (x ≫ U.ι) (D.line.opens i) →
        D.section i B (x ≫ U.ι) = ofSection c B x * w i B x) ∧
      (∀ a, LandsIn (G.chart.point a) U → AnalyticAt ℂ H a ∧ H a ≠ 0) ∧
      (∀ a (x : Spec (of ℂ) ⟶ U), x ≫ U.ι = G.chart.point a →
        H a * ofSection c _ x = P.vacuumScale s * entireTheta (stdSpace (P.E s) Unit).vacElem a) ∧
      ∃ (Y : P.Φ s → (Spec (of (TrivSqZeroExt (𝓞 M.F) (𝓞 M.F))) ⟶ U)),
        (∀ τ, sqZeroReduction (𝓞 M.F) (𝓞 M.F) ≫ Y τ = z ∧
          (Y τ ≫ U.ι) ≫ D.group.hom = intDualBase M.F ∧
          IsJet (fun v ↦ (e v).left) 0 (LinearMap.applyₗ (Pi.single (τ,()) ((physicalPrimitiveCoordinates P s).scale τ)))
            (specMap (dualMap σ) ≫ Y τ ≫ U.ι)) ∧
        ∃ (S : Type) (_ : Fintype S) (r : S → Γ(U,⊤)),
          (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
            ∃ (W : (U : Scheme).Opens) (j : I ↪ S),
              LandsIn (integralBase M.F.val.toRingHom p ≫ z) W ∧
              IsEtaleChart (U.ι ≫ D.group.hom) W
                (fun i ↦ (U : Scheme).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (r (j i)))) ∧
          let A := Matrix.of fun i j ↦ (ofSection (r i) _ (Y (η.symm j))).snd
          (∃ (n : ℕ) (C : Matrix I S (𝓞 M.F)), C * A =
            (NumberField.discr (P.E s) : 𝓞 M.F) ^ n • (1 : Matrix I I (𝓞 M.F))) ∧
          ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (h : M.F ≤ K),
            ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (j : K ≤ T),
              let A' := A.map (ringOfIntegersIncl (h.trans j))
              ∃ (B : Matrix I S (𝓞 T)) (E : Matrix S I (𝓞 T)),
                E * (B * A') = A' ∧ (B * A').det ≠ 0 := by
  intro M G D L e σ I η
  obtain ⟨U,z,w,c,H,hz,frame,one,rigid,read,hol,vac,T,fin,r,charts⟩ := physicalIntegralModel_originEtaleCharts P s
  obtain ⟨Y,hy⟩ := physicalPrimitive_jets_on_origin_open P s U z hz
  let := Fintype.ofFinite T
  let f := U.ι ≫ D.group.hom
  have zf : z ≫ f = 𝟙 _ := by
    dsimp only [f]
    rw [← Category.assoc,hz]
    exact (0 : Over.mk (𝟙 _) ⟶ D.group).w
  have localCharts (p : ℕ) [Fact p.Prime] [PadicPlace p] :
      ∃ (W : (U : Scheme).Opens) (j : I ↪ T),
        LandsIn (integralBase M.F.val.toRingHom p ≫ z) W ∧
        IsEtaleChart f W (fun i ↦ (U : Scheme).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (r (j i))) := by
    let R := embValRing (p := p)
    let κ := IsLocalRing.ResidueField R
    let red := specMap (IsLocalRing.residue R)
    let q := integralBase M.F.val.toRingHom p
    let u := q ≫ z
    have uf : u ≫ f = q := (Category.assoc ..).trans ((congrArg (q ≫ ·) zf).trans (Category.comp_id q))
    obtain ⟨W,j,hit,et⟩ := charts M.F.val.toRingHom p κ red (red ≫ u)
      (by rw [Category.assoc,uf])
    refine ⟨W,j,landsIn_iff_mem.mpr ?_,et⟩
    have hc : red (IsLocalRing.closedPoint κ) = IsLocalRing.closedPoint R :=
      IsLocalRing.comap_closedPoint (IsLocalRing.residue R)
    exact hc ▸ landsIn_iff_mem.mp hit
  obtain ⟨n,C,clear⟩ := physical_clear_primitive_matrix P s U z hz Y hy T r localCharts
  refine ⟨U,z,w,c,H,hz,frame,one,rigid,read,hol,vac,Y,hy,T,inferInstance,r,localCharts,⟨n,C,clear⟩,?_⟩
  apply integral_factorization_of_scalar_inverse M.F _ C _ _ clear
  exact pow_ne_zero n (Int.cast_ne_zero.mpr (discr_ne_zero _))

/-- On the open of the normalized vacuum, one tuple of global integral
functions vanishes at the arithmetic identity. Its derivatives at the
fixed primitive period vectors are a power of the CM field discriminant
times the identity matrix, including at the ramified primes. -/
theorem physicalIntegralModel_prescribedPrimitiveRows (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let D := G.principal
    let L := D.model G.parallelogram
    let e := markedExpMap (M := L) G.uniformisation
    let σ := M.F.val.toRingHom.comp (algebraMap (𝓞 M.F) M.F)
    ∃ (U : D.group.left.Opens) (z : Spec (of (𝓞 M.F)) ⟶ U) (w : D.chart → PointFn U)
      (c : Γ(U,⊤)) (H : (P.Φ s × Unit → ℂ) → ℂ),
      z ≫ U.ι = L.origin ∧ (D.line.pull U.ι).IsFrame w ∧ H 0 = 1 ∧
      (∀ i (B : CommRingCat) (b : Spec B ⟶ Spec (of (𝓞 M.F))), LandsIn (b ≫ L.origin) (D.line.opens i) →
        w i B (b ≫ z) = D.rigidification i B b) ∧
      (∀ i (B : CommRingCat) (x : Spec B ⟶ U), LandsIn (x ≫ U.ι) (D.line.opens i) →
        D.section i B (x ≫ U.ι) = ofSection c B x * w i B x) ∧
      (∀ a, LandsIn (G.chart.point a) U → AnalyticAt ℂ H a ∧ H a ≠ 0) ∧
      (∀ a (x : Spec (of ℂ) ⟶ U), x ≫ U.ι = G.chart.point a →
        H a * ofSection c _ x = P.vacuumScale s * entireTheta (stdSpace (P.E s) Unit).vacElem a) ∧
      ∃ (n : ℕ) (b : P.Φ s → Γ(U,⊤)) (Y : P.Φ s → (Spec (of (TrivSqZeroExt (𝓞 M.F) (𝓞 M.F))) ⟶ U)),
        (∀ i, ofSection (b i) _ z = 0) ∧
        (∀ τ, sqZeroReduction (𝓞 M.F) (𝓞 M.F) ≫ Y τ = z ∧ (Y τ ≫ U.ι) ≫ D.group.hom = intDualBase M.F ∧
          IsJet (fun v ↦ (e v).left) 0 (LinearMap.applyₗ (Pi.single (τ,()) ((physicalPrimitiveCoordinates P s).scale τ)))
            (specMap (dualMap σ) ≫ Y τ ≫ U.ι)) ∧
        ∀ i τ, ofSection (b i) _ (Y τ) = inr (if i = τ then (NumberField.discr (P.E s) : 𝓞 M.F) ^ n else 0) := by
  intro M G D L e σ
  obtain ⟨U,z,w,c,H,hz,frame,one,rigid,read,hol,vac,Y,hy,T,fin,r,_,⟨n,C,clear⟩,_⟩ :=
    physicalIntegralModel_cotangentRowFamily P s
  let I := Fin (Fintype.card (P.Φ s))
  let η := Fintype.equivFin (P.Φ s)
  let f := U.ι ≫ D.group.hom
  have zf : z ≫ f = 𝟙 _ := by
    dsimp only [f]
    rw [← Category.assoc,hz]
    exact (0 : Over.mk (𝟙 _) ⟶ D.group).w
  let d := (NumberField.discr (P.E s) : 𝓞 M.F) ^ n
  obtain ⟨b,zero,der⟩ := centered_matrix_functions f z zf (fun j : I ↦ Y (η.symm j))
    (fun j ↦ (hy _).1) (fun j ↦ (Category.assoc ..).symm.trans (hy _).2.1) r d C clear
  refine ⟨U,z,w,c,H,hz,frame,one,rigid,read,hol,vac,n,fun i ↦ b (η i),Y,fun i ↦ zero _,hy,fun i τ ↦ ?_⟩
  simpa only [Equiv.symm_apply_apply,EmbeddingLike.apply_eq_iff_eq] using der (η i) (η τ)

private theorem normalize_rows_on_open {B I : Type} [CommRing B] [DecidableEq I]
    (A : Over (Spec (of B))) (o : Spec (of B) ⟶ A.left) (ho : o ≫ A.hom = 𝟙 _)
    (U : A.left.Opens) (z : Spec (of B) ⟶ U) (hz : z ≫ U.ι = o)
    (Y : I → (Spec (of (TrivSqZeroExt B B)) ⟶ U))
    (base : ∀ j, sqZeroReduction B B ≫ Y j = z) (overBase : ∀ j, (Y j ≫ U.ι) ≫ A.hom = specMap (inlHom B B))
    (r : I → Γ(U,⊤)) (zero : ∀ i, ofSection (r i) _ z = 0) (d : B) (n : ℕ)
    (der : ∀ i j, ofSection (r i) _ (Y j) = inr (if i = j then d ^ n else 0)) :
    ∃ (V : A.left.Opens) (_ : V ≤ U) (b : I → Γ(A.left,V)),
      ∀ (R : Type) [CommRing R] (χ : B →+* R), IsUnit (χ d) →
        LandsIn (specMap χ ≫ o) V ∧ (∀ i, ofSection (b i) _ (specMap χ ≫ o) = 0) ∧
        ∀ i j, ofSection (b i) _ (specMap (dualMap χ) ≫ Y j ≫ U.ι) = inr (if i = j then (1 : R) else 0) := by
  classical
  obtain ⟨V,sub,v,_,_,covers,ratio⟩ := exists_unit_sections (A := A) U (fun _ : Unit ↦ 1) (fun _ ↦ d ^ n)
  let b (i : I) : Γ(A.left,V) := v () * A.left.presheaf.map (homOfLE sub).op (U.topIso.hom (r i))
  have value (i) {C : CommRingCat} (x : Spec C ⟶ U) (g : of B ⟶ C)
      (xb : (x ≫ U.ι) ≫ A.hom = Spec.map g) (hit : LandsIn (x ≫ U.ι) V) :
      ofSection (b i) C (x ≫ U.ι) * g (d ^ n) = ofSection (r i) C x := by
    have vunit := ratio () (x ≫ U.ι) g xb hit
    have ev : ofSection (b i) C (x ≫ U.ι) = ofSection (v ()) _ (x ≫ U.ι) *
        ofSection (r i) C x := by
      calc
        _ = (evalSection (x ≫ U.ι) hit).hom (b i) := ofSection_eq hit _
        _ = _ := by
          change (evalSection (x ≫ U.ι) hit).hom (v () * _) = _
          rw [map_mul,← ofSection_eq hit,← ofSection_eq hit,ofSection_map _ _ hit,ofSection_topIso_hom]
    rw [ev,mul_right_comm,vunit,map_one,one_mul]
  refine ⟨V,sub,b,fun R _ χ hd ↦ ?_⟩
  have inU : LandsIn (specMap χ ≫ o) U := by
    rw [← hz,← Category.assoc,← landsIn_preimage,U.ι_preimage_self]
    exact landsIn_top
  have baseo : (specMap χ ≫ o) ≫ A.hom = specMap χ := by rw [Category.assoc,ho,Category.comp_id]
  have hit : LandsIn (specMap χ ≫ o) V := covers _ (ofHom χ) baseo inU (by simpa using hd.pow n)
  have yz : (specMap χ ≫ z) ≫ U.ι = specMap χ ≫ o := by rw [Category.assoc,hz]
  refine ⟨hit,fun i ↦ ?_,fun i j ↦ ?_⟩
  · have eqn := value i (specMap χ ≫ z) (ofHom χ) (yz.symm ▸ baseo) (yz.symm ▸ hit)
    rw [yz,isRegularOn_ofSection (r i) (ofHom χ) z landsIn_top,zero,map_zero] at eqn
    apply (show IsUnit (χ (d ^ n)) by simpa using hd.pow n).mul_right_cancel
    exact eqn.trans (zero_mul _).symm
  · let g := (inlHom R R).comp χ
    let x := specMap (dualMap χ) ≫ Y j
    have based : sqZeroReduction R R ≫ x ≫ U.ι = specMap χ ≫ o := by
      dsimp only [x]
      rw [Category.assoc,← Category.assoc (sqZeroReduction R R),
        red_dual_natural,Category.assoc,← Category.assoc (sqZeroReduction B B),base,hz]
    have hitx : LandsIn (x ≫ U.ι) V := (isSqZeroExt_fstHom (R := R) (M := R)).landsIn_of_comp (based.symm ▸ hit)
    have bx : (x ≫ U.ι) ≫ A.hom = specMap g := by
      dsimp only [x,g]
      rw [Category.assoc,Category.assoc,← Category.assoc (Y j),overBase,inc_dual_natural]
      exact (Spec.map_comp _ _).symm
    have eqn := value i x (ofHom g) bx hitx
    have ex : ofSection (r i) _ x = dualMap χ (ofSection (r i) _ (Y j)) :=
      isRegularOn_ofSection (r i) (ofHom (dualMap χ)) (Y j) landsIn_top
    have hunit : IsUnit (g (d ^ n)) := (by simpa only [map_pow] using hd.pow n : IsUnit (χ (d ^ n))).map (inlHom R R)
    change ofSection (b i) _ (specMap (dualMap χ) ≫ Y j ≫ U.ι) = _
    rw [← Category.assoc]
    apply hunit.mul_right_cancel
    change ofSection (b i) _ (x ≫ U.ι) * (ofHom g) (d ^ n) = _
    rw [eqn,ex,der]
    change dualMap χ (inr (if i = j then d ^ n else 0)) =
      inr (if i = j then (1 : R) else 0) * inl (χ (d ^ n))
    rw [inr_mul_inl]
    apply TrivSqZeroExt.ext
    · change χ (0 : B) + 0 = 0
      simp
    · rw [snd_dualMap,snd_inr,snd_inr]
      by_cases h : i = j <;> simp [h]

private theorem etale_near_prescribed_rows {X S : Scheme.{0}} {f : X ⟶ S} {R I : Type}
    [CommRing R] [IsLocalRing R] [Fintype I] [DecidableEq I]
    (dim : SmoothOfRelativeDimension (Fintype.card I) f)
    (u : Spec (of R) ⟶ X) (v : I → (Spec (of (TrivSqZeroExt R R)) ⟶ X))
    (base : ∀ j, sqZeroReduction R R ≫ v j = u) (overBase : ∀ j, v j ≫ f = specMap (inlHom R R) ≫ u ≫ f)
    {V : X.Opens} (hit : LandsIn u V) (b : I → Γ(X,V))
    (norm : ∀ i j, ofSection (b i) _ (v j) = inr (if i = j then (1 : R) else 0)) :
    ∃ (W : X.Opens) (h : W ≤ V), LandsIn u W ∧
      IsEtaleChart f W (fun i ↦ X.presheaf.map (homOfLE h).op (b i)) := by
  obtain ⟨W,y,hu,et⟩ := exists_isEtaleChart (u (IsLocalRing.closedPoint R)) dim
  obtain ⟨O,aff,mem,sub⟩ := exists_isAffineOpen_mem_and_subset (show u (IsLocalRing.closedPoint R) ∈ W ⊓ V from
    ⟨hu,landsIn_iff_mem.mp hit⟩)
  let α := sub.trans (inf_le_left : W ⊓ V ≤ W)
  let β := sub.trans (inf_le_right : W ⊓ V ≤ V)
  let raw (i : I) := X.presheaf.map (homOfLE α).op (y (Fintype.equivFin I i))
  have chart : IsEtaleChart f O raw := (et.reindex (Fintype.equivFin I)).mono α
  let z (i) := X.presheaf.map (homOfLE β).op (b i)
  let J := Matrix.of fun i j ↦ chart.gradient aff j (z i)
  have inside : LandsIn u O := landsIn_iff_mem.mpr mem
  let eval := (evalSection u inside).hom
  let T := Matrix.of fun i j ↦ (ofSection (raw i) _ (v j)).snd
  have prod : eval.mapMatrix J * T = 1 := by
    apply Matrix.ext
    intro i j
    have iv : LandsIn (v j) O := (isSqZeroExt_fstHom (R := R) (M := R)).landsIn_of_comp ((base j).symm ▸ inside)
    have row := gradient_on_dual_points aff chart u inside (v j) (base j) (overBase j) (z i)
    rw [show ofSection (z i) _ (v j) = ofSection (b i) _ (v j) from ofSection_map _ _ iv,norm,snd_inr] at row
    change (∑ k, eval (J i k) * T k j) = _
    simpa only [J,T,eval,Matrix.of_apply,ofSection_eq inside,Matrix.one_apply] using row.symm
  have det : IsUnit (ofSection J.det _ u) := by
    rw [ofSection_eq inside]
    change IsUnit (eval J.det)
    rw [RingHom.map_det]
    exact Matrix.isUnit_det_of_right_inverse prod
  let sub' := X.basicOpen_le J.det
  refine ⟨X.basicOpen J.det,sub'.trans β,(landsIn_basicOpen inside _).mpr det,?_⟩
  convert chart.of_basicOpen_jacobian aff z using 1
  funext i
  exact X.presheaf.map_comp_apply (homOfLE β).op (homOfLE sub').op (b i)

/-- One tuple of regular functions has the prescribed primitive CM
differentials on the discriminant open of the signed arithmetic frame. At
every local reading on that base, the very same functions give an étale
chart around the identity. The scaled vacuum is read in the same frame. -/
theorem physicalIntegralModel_prescribedEtaleFunctions (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let D := G.principal
    let L := D.model G.parallelogram
    let e := markedExpMap (M := L) G.uniformisation
    let δ := (NumberField.discr (P.E s) : 𝓞 M.F)
    ∃ (U : D.group.left.Opens) (z : Spec (of (𝓞 M.F)) ⟶ U) (w : D.chart → PointFn U)
      (c : Γ(U,⊤)) (H : (P.Φ s × Unit → ℂ) → ℂ),
      z ≫ U.ι = L.origin ∧ (D.line.pull U.ι).IsFrame w ∧ H 0 = 1 ∧
      (∀ i (B : CommRingCat) (a : Spec B ⟶ Spec (of (𝓞 M.F))), LandsIn (a ≫ L.origin) (D.line.opens i) →
        w i B (a ≫ z) = D.rigidification i B a) ∧
      (∀ i (B : CommRingCat) (x : Spec B ⟶ U), LandsIn (x ≫ U.ι) (D.line.opens i) →
        D.section i B (x ≫ U.ι) = ofSection c B x * w i B x) ∧
      (∀ a, LandsIn (G.chart.point a) U → AnalyticAt ℂ H a ∧ H a ≠ 0) ∧
      (∀ a (x : Spec (of ℂ) ⟶ U), x ≫ U.ι = G.chart.point a →
        H a * ofSection c _ x = P.vacuumScale s * entireTheta (stdSpace (P.E s) Unit).vacElem a) ∧
      ∃ (V : D.group.left.Opens) (_ : V ≤ U) (b : P.Φ s → Γ(D.group.left,V)),
        (∀ (R : Type) [CommRing R] (χ : 𝓞 M.F →+* R), IsUnit (χ δ) →
          LandsIn (specMap χ ≫ L.origin) V ∧ ∀ i, ofSection (b i) _ (specMap χ ≫ L.origin) = 0) ∧
        (∀ i τ, fderiv ℂ (fun a ↦ ofSection (b i) _ (e a).left) 0
          (Pi.single (τ,()) ((physicalPrimitiveCoordinates P s).scale τ)) = if i = τ then 1 else 0) ∧
        ∀ (R : Type) [CommRing R] [IsLocalRing R] (χ : 𝓞 M.F →+* R), IsUnit (χ δ) →
          ∃ (W : D.group.left.Opens) (sub : W ≤ V), LandsIn (specMap χ ≫ L.origin) W ∧
            IsEtaleChart D.group.hom W (fun i ↦ D.group.left.presheaf.map (homOfLE sub).op (b i)) := by
  intro M G D L e δ
  obtain ⟨U,z,w,c,H,hz,frame,one,rigid,read,hol,vac,n,r,Y,zero,hy,rows⟩ :=
    physicalIntegralModel_prescribedPrimitiveRows P s
  have origin : L.origin ≫ D.group.hom = 𝟙 _ := (0 : Over.mk (𝟙 _) ⟶ D.group).w
  obtain ⟨V,sub,b,values⟩ := normalize_rows_on_open D.group L.origin origin U z hz Y (fun j ↦ (hy j).1)
    (fun j ↦ (hy j).2.1) r zero δ n rows
  refine ⟨U,z,w,c,H,hz,frame,one,rigid,read,hol,vac,V,sub,b,fun R _ χ unit ↦
    ⟨(values R χ unit).1,(values R χ unit).2.1⟩,?_,?_⟩
  · let σ := M.F.val.toRingHom.comp (algebraMap (𝓞 M.F) M.F)
    have unit : IsUnit (σ δ) := by
      change IsUnit (σ (NumberField.discr (P.E s) : 𝓞 M.F))
      rw [map_intCast]
      exact IsUnit.mk0 _ (Int.cast_ne_zero.mpr (discr_ne_zero _))
    have exp0 : (e 0).left = specMap σ ≫ L.origin := by rw [map_zero]; exact (comp_zeroSection _).symm
    have inside : LandsIn (e 0).left V := exp0 ▸ (values ℂ σ unit).1
    intro i τ
    have er := (hy τ).2.2.ofSection_eq inside (b i)
    have col := congrArg snd (er.symm.trans ((values ℂ σ unit).2.2 i τ))
    simp only [snd_add,snd_inl,snd_inr,zero_add,LinearMap.applyₗ_apply_apply,ContinuousLinearMap.coe_coe] at col
    convert col using 1
    rfl
  · intro R _ _ χ unit
    let u := specMap χ ≫ L.origin
    let v (j) := specMap (dualMap χ) ≫ Y j ≫ U.ι
    have base (j) : sqZeroReduction R R ≫ v j = u := by
      dsimp only [v,u]
      rw [← Category.assoc,red_dual_natural,Category.assoc,← Category.assoc (sqZeroReduction _ _),(hy j).1,hz]
      rfl
    have overBase (j) : v j ≫ D.group.hom = specMap (inlHom R R) ≫ u ≫ D.group.hom := by
      have lhs : v j ≫ D.group.hom = specMap (dualMap χ) ≫ intDualBase M.F :=
        (Category.assoc ..).trans (congrArg (specMap (dualMap χ) ≫ ·) (hy j).2.1)
      have rhs : u ≫ D.group.hom = specMap χ :=
        (Category.assoc ..).trans ((congrArg (specMap χ ≫ ·) origin).trans (Category.comp_id _))
      exact lhs.trans ((inc_dual_natural χ).trans (congrArg (specMap (inlHom R R) ≫ ·) rhs.symm))
    exact etale_near_prescribed_rows M.dimension u v base overBase (values R χ unit).1 b (values R χ unit).2.2

open CategoryTheory.Limits in
/-- The physical arithmetic zero has one tuple of regular coordinates over
a finite coefficient extension. On every further extension the tuple obtained
there is étale near the integral zero at *every* valuation-ring reading,
including the ramified primes. -/
theorem physicalIntegralModel_etaleRows_allPlaces (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let D := M.stage.principal
    let L := D.model M.stage.parallelogram
    ∃ (U : D.group.left.Opens) (z : Spec (of (𝓞 M.F)) ⟶ U) (w : D.chart → PointFn U),
      z ≫ U.ι = L.origin ∧ (D.line.pull U.ι).IsFrame w ∧
      ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (h : M.F ≤ K),
        ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (j : K ≤ T),
          let g := ringOfIntegersIncl (h.trans j)
          let f := U.ι ≫ D.group.hom
          let X := pullback f (specMap g)
          let π := pullback.fst f (specMap g)
          let f' := pullback.snd f (specMap g)
          ∃ (o : Spec (of (𝓞 T)) ⟶ X) (b : P.Φ s → Γ(X,⊤)),
            o ≫ π = specMap g ≫ z ∧ o ≫ f' = 𝟙 _ ∧
            ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ W : X.Opens,
              LandsIn (integralBase T.val.toRingHom p ≫ o) W ∧ IsEtaleChart f' W
                (fun i ↦ X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (b i)) := by
  intro M D L
  obtain ⟨U,z,w,_,_,hz,frame,_,_,_,_,_,Y,hy,J,fin,r,charts,_,K,nf,h,factors⟩ :=
    physicalIntegralModel_cotangentRowFamily P s
  refine ⟨U,z,w,hz,frame,K,nf,h,?_⟩
  intro T _ j g f X π f'
  have zf : z ≫ f = 𝟙 _ := by
    dsimp only [f]
    rw [← Category.assoc,hz]
    exact (0 : Over.mk (𝟙 _) ⟶ D.group).w
  let o : Spec (of (𝓞 T)) ⟶ X := pullback.lift (specMap g ≫ z) (𝟙 _)
    (by rw [Category.assoc,zf,Category.comp_id,Category.id_comp])
  have oπ : o ≫ π = specMap g ≫ z := pullback.lift_fst ..
  have of' : o ≫ f' = 𝟙 _ := pullback.lift_snd ..
  let I := Fin (Fintype.card (P.Φ s))
  let η := Fintype.equivFin (P.Φ s)
  let Y' (i : I) := Y (η.symm i)
  let A := (Matrix.of fun t i ↦ (ofSection (r t) _ (Y' i)).snd).map g
  obtain ⟨B,E,recovers,nz⟩ := factors T j
  obtain ⟨b,test⟩ := etale_functions_of_integral_factorization f z Y' (fun i ↦ (hy _).1)
    (fun i ↦ (Category.assoc ..).symm.trans (hy _).2.1) r g B E A (fun _ _ ↦ rfl) recovers nz
  refine ⟨o,b ∘ η,oπ,of',?_⟩
  intro p _ _
  let R := embValRing (p := p)
  let β : 𝓞 T →+* R := (T.val.toRingHom.comp (algebraMap (𝓞 T) T)).codRestrict
    R.toSubring (norm_ringOfIntegers_le (ιₚ.comp T.val.toRingHom))
  have inj : Function.Injective β := fun a b h ↦ RingOfIntegers.ext
    (Subtype.ext (congrArg (fun v : R ↦ (v : ℂ)) h))
  let q := integralBase T.val.toRingHom p
  have chain : specMap (β.comp g) = q ≫ specMap g := Spec.map_comp (ofHom g) (ofHom β)
  obtain ⟨W,hit,et⟩ := test R β inj (q ≫ o) (by rw [Category.assoc,oπ,chain,Category.assoc])
    (by rw [Category.assoc,of',Category.comp_id]; rfl) (by
      obtain ⟨W,i,hit,et⟩ := charts p
      exact ⟨W,i,hit,et⟩)
  exact ⟨W,hit,et.reindex η⟩

end ERH.VacuumDescent.CubicalFibreModel
