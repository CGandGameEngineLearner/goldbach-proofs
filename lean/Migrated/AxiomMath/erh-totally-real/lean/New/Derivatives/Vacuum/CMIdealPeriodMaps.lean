import New.Derivatives.Vacuum.AlgebraicCMPeriodMap
import New.Derivatives.Vacuum.PhysicalCMVariety
import New.Derivatives.Field.HalfIdeal

/-! # Period maps between the integer lattice and the physical half-ideal -/

noncomputable section

open AlgebraicGeometry CategoryTheory New New.Variety New.Space NumberField
open scoped nonZeroDivisors

namespace ERH.VacuumDescent.CubicalFibreModel

/-- A nonzero ideal and its inverse give a two-term expression for one. -/
theorem ideal_dual_pair {E : Type} [Field E] [NumberField E]
    (I : Ideal (𝓞 E)) (hI : I ≠ ⊥) :
    ∃ (a : Fin 2 → 𝓞 E) (b : Fin 2 → E), (∀ j, a j ∈ I) ∧
      (∀ j, b j ∈ (I : FractionalIdeal (𝓞 E)⁰ E)⁻¹) ∧
      ∑ j, (a j : E) * b j = 1 := by
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨y, hxy⟩ := IsDedekindDomain.exists_eq_span_pair hx hn
  let J : FractionalIdeal (𝓞 E)⁰ E := I
  have hJ : J ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hI
  have member : (1 : E) ∈ J * J⁻¹ := by rw [mul_inv_cancel₀ hJ]; exact FractionalIdeal.one_mem_one _
  have decompose (z : E) (hz : z ∈ J * J⁻¹) :
      ∃ u ∈ J⁻¹, ∃ v ∈ J⁻¹, (x : E) * u + (y : E) * v = z := by
    refine FractionalIdeal.mul_induction_on hz (fun t ht d hd ↦ ?_) ?_
    · obtain ⟨t, inI, rfl⟩ := (FractionalIdeal.mem_coeIdeal (I := I) _).mp ht
      rw [hxy] at inI
      obtain ⟨p, q, rfl⟩ := Ideal.mem_span_pair.mp inI
      refine ⟨p • d, (J⁻¹).val.smul_mem p hd, q • d, (J⁻¹).val.smul_mem q hd, ?_⟩
      simp only [Algebra.smul_def, map_add, map_mul]
      ring
    · rintro z w ⟨u, hu, v, hv, rfl⟩ ⟨u', hu', v', hv', rfl⟩
      exact ⟨u + u', (J⁻¹).val.add_mem hu hu', v + v', (J⁻¹).val.add_mem hv hv', by ring⟩
  obtain ⟨u,hu,v,hv,e⟩ := decompose 1 member
  refine ⟨![x,y], ![u,v], ?_, ?_, by simpa [Fin.sum_univ_two] using e⟩
  · intro j
    fin_cases j
    · exact hx
    · rw [hxy]; exact Ideal.subset_span (by simp)
  · intro j
    fin_cases j
    · exact hu
    · exact hv

/-- Multiplication in CM coordinates, including fractional coefficients. -/
private def diagonal {E : Type} [Field E] [CMType E] (c : E) :
    (InfinitePlace E × Unit → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ Φ i.1 c • ContinuousLinearMap.proj i

private theorem diagonal_image {E : Type} [Field E] [CMType E] [WeilData E]
    (c : E) (x : Unit → E) :
    realImage (fun j ↦ c * x j) = diagonal c (realImage x) := by
  ext i
  change realImage _ i = Φ i.1 c * realImage x i
  rw [realImage_apply, realImage_apply, map_mul, mul_div_assoc]

/-- A diagonal period map between the two projective CM varieties is an algebraic
order-linear map, including when its coefficient is zero. -/
private theorem exists_diagonal {E I J : Type} [Field E] [CMType E] [Finite I] [Finite J]
    {A B : Over (Spec (.of ℂ))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    (u : Uniformisation A (InfinitePlace E × Unit → ℂ)) (v : Uniformisation B (InfinitePlace E × Unit → ℂ))
    {L : LineBundle A.left I} (emb : L.IsProjEmbedding A.hom) (par : L.picClass.ParallelogramLaw)
    {N : LineBundle B.left J} (emb' : N.IsProjEmbedding B.hom) (par' : N.picClass.ParallelogramLaw)
    (act : ∀ (c : 𝓞 E) z, u.expMap (diagonal (c : E) z) = c • u.expMap z)
    (act' : ∀ (c : 𝓞 E) z, v.expMap (diagonal (c : E) z) = c • v.expMap z)
    (d : E) (maps : ∀ z ∈ u.lattice, diagonal d z ∈ v.lattice) :
    ∃ h : A ⟶ B, IsLinear (R := 𝓞 E) h ∧ ∀ z, u.expMap z ≫ h = v.expMap (diagonal d z) := by
  by_cases hd : d = 0
  · subst d
    have zero (z : InfinitePlace E × Unit → ℂ) : diagonal (0 : E) z = 0 := by
      ext i; change Φ i.1 0 * z i = 0; simp
    refine ⟨0, ?_, fun z ↦ by rw [zero, map_zero, AddMonObj.comp_zero]⟩
    have : IsAdditive (0 : A ⟶ B) := isAdditive_of_universal (by simp)
    exact ⟨fun c ↦ by simp⟩
  have inj : Function.Injective (diagonal d) := fun z w e ↦ funext fun i ↦
    mul_left_cancel₀ ((map_ne_zero (Φ i.1)).mpr hd) (congrFun e i)
  obtain ⟨h, add, read⟩ := exists_hom_of_period_map u v emb par emb' par' _ inj maps
  have sep := isSeparatingFamily_atGeneric_of_surjective u.surjective
  rw [atGeneric_eq] at sep
  refine ⟨h, ⟨fun c ↦ sep.hom_ext fun z ↦ ?_⟩, read⟩
  rw [← Category.assoc, ModuleObj.comp_smul, Category.comp_id, ← act, read,
    ModuleObj.comp_smul, read, ← act']
  apply congrArg v.expMap
  ext i
  change Φ i.1 d * (Φ i.1 c * z i) = Φ i.1 c * (Φ i.1 d * z i)
  ring

/-- The integer-lattice variety splits off two copies of the physical stage zero.
The cross composites are explicit integral endomorphisms on that stage. -/
theorem cmBase_dualIdeal_maps {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) :
    ∃ (f : Fin 2 → (P.cmBase ⟶ P.cmVariety 0)) (g : Fin 2 → (P.cmVariety 0 ⟶ P.cmBase))
      (d : Matrix (Fin 2) (Fin 2) (𝓞 (P.E 0))),
      (∀ i, IsLinear (R := 𝓞 (P.E 0)) (f i)) ∧ (∀ i, IsLinear (R := 𝓞 (P.E 0)) (g i)) ∧
      (∑ i, f i ≫ g i) = 𝟙 P.cmBase ∧
      (∀ i j, g j ≫ f i = d i j • 𝟙 (P.cmVariety 0)) ∧ d * d = d := by
  obtain ⟨a, b, ha, hb, one⟩ := ideal_dual_pair (P.halfIdealDenom 0) P.halfIdealDenom_ne_bot
  let I := P.halfIdealDenom 0
  let J := (I : FractionalIdeal (𝓞 (P.E 0))⁰ (P.E 0))
  have hn : J ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr P.halfIdealDenom_ne_bot
  have prod (i j : Fin 2) : ∃ t : 𝓞 (P.E 0), (t : P.E 0) = b i * a j :=
    (FractionalIdeal.mem_one_iff _).mp ((FractionalIdeal.mem_inv_iff hn).mp (hb i) _
      ((FractionalIdeal.mem_coeIdeal _).mpr ⟨a j, ha j, rfl⟩))
  choose t ht using prod
  let d : Matrix (Fin 2) (Fin 2) (𝓞 (P.E 0)) := Matrix.of t
  have hd (i j) : (d i j : P.E 0) = b i * a j := ht i j
  obtain ⟨eb, pb, _, ab, lb, _, _⟩ := P.cmBase_spec
  let u := P.cmBaseUniformisation
  let v := P.cmVarietyUniformisation 0
  have av (c : 𝓞 (P.E 0)) z : v.expMap (diagonal (c : P.E 0) z) = c • v.expMap z :=
    P.cmVarietyUniformisation_smul 0 c z
  have hbmap (i : Fin 2) z (hz : z ∈ u.lattice) : diagonal (b i) z ∈ v.lattice := by
    obtain ⟨c,rfl⟩ := (lb z).mp hz
    rw [P.lattice_cmVarietyUniformisation, ← diagonal_image]
    refine mem_realLattice.mpr ⟨_, ?_, rfl⟩
    change (fun _ : Unit ↦ b i * (c : P.E 0)) ∈ idealLattice (P.E 0) Unit
    rw [P.mem_idealLattice_iff_mem_halfIdeal]
    rw [mul_comm]
    exact (J⁻¹).val.smul_mem c (hb i)
  have hamap (i : Fin 2) z (hz : z ∈ v.lattice) : diagonal (a i : P.E 0) z ∈ u.lattice := by
    rw [P.lattice_cmVarietyUniformisation] at hz
    obtain ⟨γ,hγ,rfl⟩ := mem_realLattice.mp hz
    have hγ' : (fun _ : Unit ↦ γ ()) ∈ idealLattice (P.E 0) Unit := hγ
    obtain ⟨n,hn⟩ := (P.mem_idealLattice_iff_forall_mul_mem (s := 0) _).mp hγ' (a i) (ha i)
    apply (lb _).mpr
    refine ⟨n, ?_⟩
    rw [← diagonal_image]
    apply congrArg realImage
    funext j
    rw [hn, mul_comm]
  choose f lf rf using fun i ↦ exists_diagonal u v eb pb (P.isProjEmbedding_cmVarietyBundle 0)
    (P.parallelogramLaw_cmVarietyBundle 0) ab av (b i) (hbmap i)
  choose g lg rg' using fun i ↦ exists_diagonal v u (P.isProjEmbedding_cmVarietyBundle 0)
    (P.parallelogramLaw_cmVarietyBundle 0) eb pb av ab (a i : P.E 0) (hamap i)
  refine ⟨f, g, d, lf, lg, ?_, ?_, ?_⟩
  · have sep := isSeparatingFamily_atGeneric_of_surjective u.surjective
    rw [atGeneric_eq] at sep
    refine sep.hom_ext fun z ↦ ?_
    rw [Fin.sum_univ_two, AddMonObj.comp_add, Category.comp_id, ← Category.assoc, rf,
      ← Category.assoc, rf, rg', rg', ← map_add]
    apply congrArg u.expMap
    funext i
    have e := congrArg (Φ i.1) one
    rw [Fin.sum_univ_two, map_add, map_mul, map_mul, map_one] at e
    change Φ i.1 (a 0) * (Φ i.1 (b 0) * z i) + Φ i.1 (a 1) * (Φ i.1 (b 1) * z i) = z i
    linear_combination z i * e
  · intro i j
    have sep := isSeparatingFamily_atGeneric_of_surjective v.surjective
    rw [atGeneric_eq] at sep
    refine sep.hom_ext fun z ↦ ?_
    rw [← Category.assoc, rg', rf, ModuleObj.comp_smul, Category.comp_id, ← av]
    apply congrArg v.expMap
    funext w
    change Φ w.1 (b i) * (Φ w.1 (a j) * z w) = Φ w.1 (d i j) * z w
    rw [hd, map_mul, mul_assoc]
  · ext i j
    change ((∑ l, d i l * d l j : 𝓞 (P.E 0)) : P.E 0) = d i j
    simp only [Fin.sum_univ_two, map_add, map_mul, hd]
    rw [Fin.sum_univ_two] at one
    linear_combination b i * (a j : P.E 0) * one

end ERH.VacuumDescent.CubicalFibreModel
