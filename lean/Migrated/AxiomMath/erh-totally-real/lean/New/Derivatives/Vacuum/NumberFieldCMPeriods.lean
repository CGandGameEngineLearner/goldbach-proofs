import Lib.Shimura.AbelianScheme.CMPeriodIdeals
import New.Derivatives.Vacuum.CMTypeExponential
import New.Derivatives.Vacuum.PhysicalCMTangentSpecialization

/-! # Number-field abelian varieties with the physical CM type and ideal periods -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField New New.Space
open scoped nonZeroDivisors
namespace ERH.CMReduction

variable {E : Type} [Field E] [CMType E]

/-- From any projective complex model with the specified full CM type, construct a
projective abelian variety over a number field. In coordinates indexed by the original
places its periods are the embeddings of one invertible fractional ideal of the CM field. -/
theorem exists_numberField_ideal_uniformisation {ι : Type} [Finite ι]
    (X : Over (Spec (.of ℂ))) [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    (L : LineBundle X.left ι) (emb : L.IsProjEmbedding X.hom) (par : L.picClass.ParallelogramLaw)
    (hd : SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) X.hom)
    (uX : Uniformisation X (InfinitePlace E × Unit → ℂ))
    (action : ∀ (a : 𝓞 E) z, uX.expMap (fun j ↦ Φ j.1 (a : E) * z j) = a • uX.expMap z) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
      (B : Over (Spec (.of K))) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 E) B)
      (N : LineBundle B.left ι), N.IsProjEmbedding B.hom ∧ N.picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) B.hom ∧
      ∃ (I : (FractionalIdeal (𝓞 E)⁰ E)ˣ)
        (u : Uniformisation ((Over.pullback (specMap K.val.toRingHom)).obj B) (InfinitePlace E × Unit → ℂ)),
        (∀ (a : 𝓞 E) z, u.expMap (fun j ↦ Φ j.1 (a : E) * z j) = a • u.expMap z) ∧
        ∀ w, w ∈ u.lattice ↔ ∃ a ∈ (I : FractionalIdeal (𝓞 E)⁰ E), w = fun j ↦ Φ j.1 a := by
  classical
  obtain ⟨K, _, B, _, _, ⟨N, hN, hpar⟩, dim, W, z, m, Q, chart, unit, eqn⟩ :=
    exists_projective_numberField_cm_type X L emb par hd uX action
  let σ := K.val.toRingHom
  have hz := chart.comp_base (CommRingCat.ofHom σ)
  rw [Category.comp_id] at hz
  let ord := Fintype.equivFin (InfinitePlace E)
  let φ (i : Fin (Fintype.card (InfinitePlace E))) := Φ (ord.symm i)
  obtain ⟨v, hv⟩ := exists_uniformisation_of_tangent_matrices σ B hN dim hz
    (fun a i ↦ φ i (a : E)) (Q.map σ) (unit.map σ.mapMatrix) eqn
  have degree : Module.finrank ℚ E = 2 * Fintype.card (Fin (Fintype.card (InfinitePlace E))) := by
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank, IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
    simp [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  have stable (a : 𝓞 E) (y : v.lattice) : (fun i ↦ φ i (a : E) * y.val i) ∈ v.lattice := by
    rw [v.eq_zero_iff, hv, (v.eq_zero_iff _).1 y.property, smul_zero]
  have rank : Module.finrank ℤ v.lattice = Module.finrank ℚ E := by
    rw [ZLattice.rank ℝ, finrank_real_of_complex, Module.finrank_fintype_fun_eq_card, degree]
  have : Nontrivial v.lattice := Module.nontrivial_of_finrank_pos (R := ℤ)
    (rank.symm ▸ Module.finrank_pos (R := ℚ) (M := E))
  obtain ⟨generator, hn⟩ := exists_ne (0 : v.lattice)
  obtain ⟨nonzero, I, _, period⟩ := Periods.exists_periodIdeal φ degree v.lattice stable generator hn
  let idx : Fin (Fintype.card (InfinitePlace E)) ≃ InfinitePlace E × Unit :=
    ord.symm.trans (Equiv.prodPUnit _).symm
  let scale := LinearEquiv.piCongrRight (fun i ↦ LinearEquiv.smulOfNeZero ℂ ℂ (generator.val i) (nonzero i))
  let T := ((LinearEquiv.funCongrLeft ℂ ℂ idx).trans scale).toContinuousLinearEquiv
  have coord (w) (i) : T w i = generator.val i * w (idx i) := rfl
  refine ⟨K,inferInstance,B,inferInstance,inferInstance,N,hN,hpar,dim,I,v.ofLinearEquiv T,?_,?_⟩
  · intro a w
    change v.expMap (T _) = a • v.expMap (T w)
    rw [← hv]
    apply congrArg v.expMap
    funext i
    change generator.val i * (φ i (a : E) * w (idx i)) = φ i (a : E) * (generator.val i * w (idx i))
    ring
  · intro w
    rw [Uniformisation.mem_lattice_ofLinearEquiv, period]
    refine exists_congr fun a ↦ and_congr_right fun _ ↦ ⟨fun e ↦ ?_, fun e ↦ ?_⟩
    · funext j
      obtain ⟨i, rfl⟩ := idx.surjective j
      exact mul_left_cancel₀ (nonzero i) ((congrFun e i).trans (mul_comm ..))
    · subst w
      exact funext fun i ↦ mul_comm _ _

end ERH.CMReduction

namespace ERH.VacuumDescent.CubicalFibreModel

/-- At every stage of the physical tower the number-field fibre with ideal
periods exists without a descent or good-reduction premise. -/
theorem exists_numberField_ideal_fibre {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (B : Over (Spec (.of K)))
      (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 (P.E s)) B) (N : LineBundle B.left (P.cmVarietyIndex s)),
      N.IsProjEmbedding B.hom ∧ N.picClass.ParallelogramLaw ∧ SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) B.hom ∧
      ∃ (I : (FractionalIdeal (𝓞 (P.E s))⁰ (P.E s))ˣ)
        (u : Uniformisation ((Over.pullback (specMap K.val.toRingHom)).obj B) (InfinitePlace (P.E s) × Unit → ℂ)),
        (∀ (a : 𝓞 (P.E s)) z, u.expMap (fun j ↦ Φ j.1 (a : P.E s) * z j) = a • u.expMap z) ∧
        ∀ w, w ∈ u.lattice ↔ ∃ a ∈ (I : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)), w = fun j ↦ Φ j.1 a :=
  CMReduction.exists_numberField_ideal_uniformisation (P.cmVariety s) (P.cmVarietyBundle s)
    (P.isProjEmbedding_cmVarietyBundle s) (P.parallelogramLaw_cmVarietyBundle s) (P.smoothOfRelativeDimension_cmVariety s)
    (P.cmVarietyUniformisation s) (P.cmVarietyUniformisation_smul s)

end ERH.VacuumDescent.CubicalFibreModel
